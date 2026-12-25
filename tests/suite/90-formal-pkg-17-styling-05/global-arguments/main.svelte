<p>x</p>
<i><u class="probe">x</u></i>

<style>
	:root:is(.a) p { border-top-style: dotted; }
	:root:is(.b:is(.c), .d .e) p { border-right-style: dotted; }
	:host:not(.f):is(.g) p { border-bottom-style: dotted; }
	:global(.x):is(.h) p { border-left-style: dotted; }
	p :global:is(.i) { float: left; }
	p:is(.j, p) { clear: both; }
	p:is(:root:is(.k) p, .l) { position: relative; }
	.probe { outline-style: dotted; }
</style>
