<script>
	async function g($derived, p) {
		return $derived(await p);
	}
	g((x) => x, 1);
</script>

<p>x</p>
