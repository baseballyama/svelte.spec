<p>x</p>
<i><u class="probe">x</u></i>

<style>
	:global(.x) p { border-top-style: dotted; }
	p :global(.x) { border-right-style: dotted; }
	p:global(.x) { border-bottom-style: dotted; }
	:global(.x) q { border-left-style: dotted; }
	q :global(.x) { float: left; }
	q:global(.x) { clear: both; }
	:global(.x) > .z > :global(.y) { position: relative; }
	:root:has(q) { table-layout: fixed; }
	:root.dark:has(.z) :global(.y) { vertical-align: top; }
	:root:has(p) :global(.y) { z-index: 3; }
	.probe { outline-style: dotted; }
</style>
