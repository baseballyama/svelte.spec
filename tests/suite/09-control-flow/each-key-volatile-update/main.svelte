<script>
	let volatile = $state(false);
	const items = [1, 2];
	function key(x) {
		return volatile ? {} : x;
	}
</script>

<button onclick={() => (volatile = true)}>volatile</button>
{#each items as item (key(item))}<span>{item}</span>{/each}
