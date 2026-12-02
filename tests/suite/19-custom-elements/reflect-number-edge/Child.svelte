<svelte:options customElement={{ tag: 'ce-t-reflect-number-edge', props: { n: { type: 'Number', reflect: true }, s: { reflect: true } } }} />

<script>
	let { n = 0, s = 'x' } = $props();
</script>

<p>{n} {s}</p>
