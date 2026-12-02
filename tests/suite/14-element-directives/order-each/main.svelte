<script>
	let items = $state([1, 2]);
	let show = $state(true);
	const act = (node, label) => {
		console.log('apply', label);
		return { destroy: () => console.log('destroy', label) };
	};
	const att = (label) => (node) => {
		console.log('attach', label);
		return () => console.log('cleanup', label);
	};
</script>

<button onclick={() => (show = false)}>hide</button>
{#if show}
	<div use:act={'outer'}>
		{#each items as item}
			<p use:act={'p' + item} {@attach att('p' + item)}></p>
		{/each}
	</div>
{/if}
