<p><b><i class="a">x</i></b></p>
<q class="c">x</q>
<u>x</u>
<i><u class="probe">x</u></i>

<style>
	p:has(i) { border-top-style: dotted; }
	p:has(b i) { border-right-style: dotted; }
	p:has(> b) { border-bottom-style: dotted; }
	p:has(.zz, .a) { border-left-style: dotted; }
	p:has(+ q) { float: left; }
	p:has(~ u) { clear: both; }
	p:has(q) { position: relative; }
	p:has(> i) { table-layout: fixed; }
	p:has(+ u) { vertical-align: top; }
	p:has(p) { z-index: 3; }
	q:has(.c) { margin-top: 3px; }
	u:has(~ q) { margin-right: 3px; }
	.probe { outline-style: dotted; }
</style>
