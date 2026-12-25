<svelte:options
	customElement={{
		tag: 'ce-t-reflect-same-value-other',
		props: { on: { type: 'Boolean', reflect: true }, n: { type: 'Number', reflect: true } }
	}}
/>

<script>
	let { on, n } = $props();
</script>

<p>{on} {n}</p>
