{#snippet s()}<i><u>x</u></i>{/snippet}
<div>{@render s()}</div>
<q><b>{@render s()}</b></q>
<p>x</p>
<h1 class="probe">x</h1>

<style>
	div i { border-top-style: dotted; }
	div > i { border-right-style: dotted; }
	q i { border-bottom-style: dotted; }
	q > i { border-left-style: dotted; }
	b > i > u { float: left; }
	p i { clear: both; }
	i i { position: relative; }
	.probe { outline-style: dotted; }
</style>
