<p>x</p>
<i><u class="probe">x</u></i>

<style>
	:global(.x) {
		.z { border-top-style: dotted; }
		&:is(.q) { border-right-style: dotted; }
		&:has(.q) { border-bottom-style: dotted; }
		b & { border-left-style: dotted; }
	}
	:global(.x) p {
		&.bar { float: left; }
	}
	p {
		&.bar { clear: both; }
	}
	.probe { outline-style: dotted; }
</style>
