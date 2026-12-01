<svelte:options customElement={{ tag: 'ce-t-reflect-attr-name', props: { fooBar: { reflect: true, attribute: 'foo-bar' } } }} />

<script>
	let { fooBar = 'x' } = $props();
</script>

<p>{fooBar}</p>
