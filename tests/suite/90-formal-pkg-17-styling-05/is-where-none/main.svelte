<p class="a"><b class="c">x</b></p>
<i><u class="probe">x</u></i>

<style>
	p:is(.c) { border-top-style: dotted; }
	:where(.d, q) { border-right-style: dotted; }
	q:is(.a) { border-bottom-style: dotted; }
	p:where(:is(.c, .z)) { border-left-style: dotted; }
	b:is(p, .a) { float: left; }
	.probe { outline-style: dotted; }
</style>
