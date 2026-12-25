<p class="a"><b class="c">x</b></p>
<i><u class="probe">x</u></i>

<style>
	p:is(.x, .a, q) { border-top-style: dotted; }
	:where(b:is(.a, .c), .y) { border-right-style: dotted; }
	p b:is(:is(.v, .w), .c:where(.u, b)) { border-bottom-style: dotted; }
	p:is(p:is(.t, .a), .s:is(.r)) { border-left-style: dotted; }
	.probe { outline-style: dotted; }
</style>
