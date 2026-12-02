<svelte:options immutable />

<script>
	let source = { n: 1 };
	$: view = source;
	$: console.log('view', view.n);
</script>

<button on:click={() => { source.n = 2; source = source; }}>same</button>
<button on:click={() => (source = { n: 3 })}>new</button>
