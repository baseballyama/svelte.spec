<p><b>x</b></p>
<i><u class="probe">x</u></i>

<style>
	@media all {
		.a { border-top-style: dotted; }
		@supports (color: red) { p { .b { border-right-style: dotted; } } }
	}
	@keyframes k { from { margin: 0 } 50% { margin: 1px } to { margin: 0 } }
	@-webkit-keyframes l { to { margin: 0 } }
	p:nth-child(1 of .c) { border-bottom-style: dotted; }
	b::part(.d) { border-left-style: dotted; }
	p:host-context(.e) { float: left; }
	p :global { .f { clear: both; } .g:is(.h) { position: relative; } }
	.i :global { .j { table-layout: fixed; } }
	:global { .k { vertical-align: top; } }
	.probe { outline-style: dotted; }
</style>
