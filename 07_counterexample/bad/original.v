module reg_add (
    input  wire       clk,
    input  wire       rst,
    input  wire [3:0] A,
    input  wire [3:0] B,
    output reg  [3:0] C
);
    always @(posedge clk) begin
        if (rst)
            C <= 4'd0;
        else
            C <= A - B;
    end
endmodule
