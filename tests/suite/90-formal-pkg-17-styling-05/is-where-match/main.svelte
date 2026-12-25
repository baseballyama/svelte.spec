<p class="a"><b class="c">x</b></p>
<i><u class="probe">x</u></i>

<style>
	p:is(.a) { border-top-style: dotted; }
	:where(b, .a) { border-right-style: dotted; }
	b:is(p .c) { border-bottom-style: dotted; }
	p:where(:global(.x)) { border-left-style: dotted; }
	p:is(.zz .z) { float: left; }
	b:where(p > q) { clear: both; }
	p:is(:is(.a)) { position: relative; }
	.probe { outline-style: dotted; }
</style>
