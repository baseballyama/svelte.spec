<script>
	let show = $state(true);
	let n = 0;
	function attachment(node) {
		const id = ++n;
		console.log('attach', id);
		return () => console.log('cleanup', id);
	}
</script>

<button onclick={() => (show = false)}>hide</button>
{#if show}
	<div {@attach attachment} {@attach attachment}></div>
{/if}
