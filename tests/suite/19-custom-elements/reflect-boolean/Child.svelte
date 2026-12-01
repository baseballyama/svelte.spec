<svelte:options customElement={{ tag: 'ce-t-reflect-boolean', props: { on: { reflect: true, type: 'Boolean' } } }} />

<script>
	let { on = true } = $props();
</script>

<p>{on}</p>
