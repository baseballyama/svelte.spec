<svelte:options customElement="ce-t-template-each-item" />

<script>
	let { label } = $props();
	let clicks = $state(0);

	$effect(() => {
		console.log('create ' + label);
		return () => console.log('destroy ' + label);
	});
</script>

<button onclick={() => clicks++}>{label} {clicks}</button>
