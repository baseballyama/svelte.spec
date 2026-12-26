{#snippet never()}<i class="a"><u>x</u></i><b>x</b>{/snippet}
<div>{#snippet inner()}<s>x</s>{/snippet}</div>
<p>x</p>
<h1 class="probe">x</h1>

<style>
	i { border-top-style: dotted; }
	.a > u { border-right-style: dotted; }
	i + b { border-bottom-style: dotted; }
	s { border-left-style: dotted; }
	div s { float: left; }
	i + p { clear: both; }
	.probe { outline-style: dotted; }
</style>
