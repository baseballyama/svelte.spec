<script>
	const items = [1, 1, 2];

	function k(x) {
		return x === 2 ? {} : x;
	}
</script>

{#each items as item (k(item))}<span>{item}</span>{/each}
