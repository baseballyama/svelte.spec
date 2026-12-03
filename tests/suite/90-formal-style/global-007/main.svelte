<script>
	let on = $state(true);
	let off = $state(false);
</script>

<p>t</p><div>t</div><i class="probe"></i>

<style>
	.c :global .b {
		border-top-style: dotted;
	}
	div :global(.b) {
		border-right-style: dotted;
	}
	:global(.c) > em span.b {
		border-bottom-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
