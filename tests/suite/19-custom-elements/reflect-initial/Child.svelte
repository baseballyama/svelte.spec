<svelte:options customElement={{ tag: 'ce-t-reflect-initial', props: { a: { reflect: true }, b: { reflect: true } } }} />

<script>
	let { a = 'fallback', b } = $props();
</script>

<p>{a}</p>
