<svelte:options customElement={{ tag: 'ce-t-reflect-json-remove', props: { list: { type: 'Array', reflect: true }, obj: { type: 'Object', reflect: true } } }} />

<script>
	let { list = [1], obj = null } = $props();
</script>

<p>{JSON.stringify(list)} {JSON.stringify(obj)}</p>
