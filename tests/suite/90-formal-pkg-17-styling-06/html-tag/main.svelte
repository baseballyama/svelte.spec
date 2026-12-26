<div>{@html '<em class="a"><i>x</i></em><b class="a">x</b>'}</div>
<b class="a">x</b>
<h1 class="probe">x</h1>

<style>
	em { border-top-style: dotted; }
	div > i { border-right-style: dotted; }
	em + b { border-bottom-style: dotted; }
	b { border-left-style: dotted; }
	.a { float: left; }
	div :global(.a) { clear: both; }
	.probe { outline-style: dotted; }
</style>
