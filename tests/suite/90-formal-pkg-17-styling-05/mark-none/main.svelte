<p><b>x</b></p>
<q>x</q>
<i><u class="probe">x</u></i>

<style>
	b > p { border-top-style: dotted; }
	p + b { border-right-style: dotted; }
	.z p > b { border-bottom-style: dotted; }
	p b.z { border-left-style: dotted; }
	p:is(b, .z) { float: left; }
	q { clear: both; }
	.probe { outline-style: dotted; }
</style>
