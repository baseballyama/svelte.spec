<svelte:options customElement={{ props: { flag: { type: 'Boolean' }, n: { type: 'Number' } } }} />

<script>
	let { flag, n } = $props();
</script>

<p>{JSON.stringify(flag)} {JSON.stringify(n)}</p>
