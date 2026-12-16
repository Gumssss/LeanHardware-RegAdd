`timescale 1ns/1ps
module tb;
    reg clk = 0;
    reg rst;
    reg [3:0] A, B;
    wire [3:0] C;
    integer fd, n;
    reg [3:0] old_c;
    reg_add dut(.clk(clk), .rst(rst), .A(A), .B(B), .C(C));
    initial begin
        fd = $fopen("06_trace/inputs.txt", "r");
        if (!fd) $fatal(1, "missing stimulus");
        while (!$feof(fd)) begin
            n = $fscanf(fd, "%d %d %d", rst, A, B);
            if (n == 3) begin
                #4 old_c = C;
                #1 clk = 1;
                #1 $display("%0d,%0d", old_c, C);
                #4 clk = 0;
            end
        end
        $fclose(fd);
        $finish(0);
    end
endmodule
