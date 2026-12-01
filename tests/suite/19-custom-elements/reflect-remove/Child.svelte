<svelte:options customElement={{ tag: 'ce-t-reflect-remove', props: { a: { reflect: true }, n: { reflect: true, type: 'Number' } } }} />

<script>
	let { a = 'x', n = 1 } = $props();
</script>

<p>{a} {n}</p>
