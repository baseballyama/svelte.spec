<p>x</p>
<i><u class="probe">x</u></i>

<style>
	p:has(:global(.x)) { border-top-style: dotted; }
	p:has(.zz, :global(.x .y)) { border-right-style: dotted; }
	p:has(:global(.x) .y) { border-bottom-style: dotted; }
	q:has(:global(.x)) { border-left-style: dotted; }
	.probe { outline-style: dotted; }
</style>
