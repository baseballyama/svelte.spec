<svelte:options customElement={{ tag: 'ce-t-attr-type-json', props: { list: { type: 'Array' }, obj: { type: 'Object' } } }} />

<script>
	let { list, obj } = $props();
</script>

<p>{Array.isArray(list)} {JSON.stringify(list)} {JSON.stringify(obj)}</p>
