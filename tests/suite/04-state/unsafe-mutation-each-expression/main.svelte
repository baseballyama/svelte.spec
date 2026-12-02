<script>
	$effect(() => {});

	let items = $state([1, 2]);
	let reads = $state(0);

	function getItems() {
		reads = reads + 1;
		return items;
	}
</script>

{#each getItems() as item}<p>{item}</p>{/each}
