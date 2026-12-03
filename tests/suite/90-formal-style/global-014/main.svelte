<script>
	let on = $state(true);
	let off = $state(false);
</script>

<span id="x">t</span><div class="b">t</div><i class="probe"></i>

<style>
	em:global(.c) {
		border-top-style: dotted;
	}
	.a ~ section.b :global .c {
		border-right-style: dotted;
	}
	*:global(.c), span.b + #y :global(.c) {
		border-bottom-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
