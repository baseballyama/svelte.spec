<svelte:options
	customElement={{
		tag: 'ce-t-reflect-same-value',
		props: { on: { type: 'Boolean', reflect: true }, n: { type: 'Number', reflect: true } }
	}}
/>

<script>
	let { on, n } = $props();
</script>

<p>{on} {n}</p>
