<svelte:options customElement={{ tag: 'x-props-option', props: { a: { type: 'String' } } }} />

<script>
	let props = $props();
</script>

<p>{props.a}</p>
