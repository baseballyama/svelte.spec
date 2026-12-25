<svelte:options
	customElement={{
		tag: 'ce-t-set-boolean-undefined',
		props: { on: { type: 'Boolean' }, text: { type: 'String' } }
	}}
/>

<script>
	let { on = true, text = 'fallback' } = $props();
</script>

<p>{on} {text}</p>
