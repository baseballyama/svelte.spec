<p class="a">x</p>
<i><u class="probe">x</u></i>

<style>
	p:has(p) { border-top-style: dotted; }
	q, p:has(p) { border-right-style: dotted; }
	:root, p:has(p) { border-bottom-style: dotted; }
	p:has(.a), .z, :global(.x) { border-left-style: dotted; }
	.probe { outline-style: dotted; }
</style>
