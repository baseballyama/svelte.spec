<script>
	const items = ['a', 'b'];
	function key(item) {
		console.log('key ' + item);
		return item;
	}
</script>

{#each items as item (key(item))}<span>{item}</span>{/each}
