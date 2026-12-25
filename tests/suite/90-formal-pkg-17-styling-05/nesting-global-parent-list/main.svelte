<p>x</p>
<i><u class="probe">x</u></i>

<style>
	.zz, :global(.x) {
		&.bar { border-top-style: dotted; }
	}
	:global(.x) :global(.y) {
		&.bar { border-right-style: dotted; }
	}
	.zz {
		:global(.x) { &.bar { border-bottom-style: dotted; } }
	}
	.probe { outline-style: dotted; }
</style>
