<svelte:options runes={false} />

<script>
	let show = true;
	const act = (node, label) => {
		console.log('apply', label);
		return { destroy: () => console.log('destroy', label, node.isConnected) };
	};
	const att = (label) => (node) => {
		console.log('attach', label);
		return () => console.log('cleanup', label, node.isConnected);
	};
</script>

<button on:click={() => (show = false)}>hide</button>
{#if show}
	<section use:act={'a'} {@attach att('b')} use:act={'c'}>
		<span use:act={'inner'}></span>
	</section>
	<p {@attach att('sibling')}></p>
{/if}
