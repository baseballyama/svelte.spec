<p class="a"><b>x</b></p>
<i><u class="probe">x</u></i>

<style>
	:root:has(.a) { border-top-style: dotted; }
	:global(.x):has(p) { border-right-style: dotted; }
	:global(.x) { &:has(.a) { border-bottom-style: dotted; } }
	:global(.x) p:has(.a) { border-left-style: dotted; }
	p:has(.a) { float: left; }
	:root:has(.zz) { clear: both; }
	:root:has(.zz) p { position: relative; }
	.probe { outline-style: dotted; }
</style>
