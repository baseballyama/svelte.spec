<p>x</p>
<i><u class="probe">x</u></i>

<style>
	:global(.x) {
		&.bar { border-top-style: dotted; }
		& .baz { border-right-style: dotted; }
		&:hover { border-bottom-style: dotted; }
		& { border-left-style: dotted; }
		.zz &.foo, &.foo { float: left; }
	}
	.probe { outline-style: dotted; }
</style>
