<svelte:options customElement="ce-t-prop-set-sync" />

<script>
	let { name = 'fallback' } = $props();

	$effect(() => {
		console.log('effect ' + name);
	});
</script>

<p>{name}</p>
