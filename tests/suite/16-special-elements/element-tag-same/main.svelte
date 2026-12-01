<script>
	let count = $state(0);
	function tag(name) {
		console.log('tag ' + name);
		return name;
	}
</script>

<svelte:element this={tag(count >= 0 ? 'p' : 'span')} title={count}><input /></svelte:element>
<button onclick={() => count++}>inc</button>
