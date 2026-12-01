<svelte:options customElement={{ tag: 'ce-t-prop-set-boolean', props: { flag: { type: 'Boolean' } } }} />

<script>
	let { flag } = $props();
</script>

<p>{JSON.stringify(flag)}</p>
