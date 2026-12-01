<svelte:options customElement={{ tag: 'ce-t-reflect-declared-only', props: { x: { reflect: true }, y: { reflect: true } } }} />

<script>
	let { y = 'why', ...rest } = $props();
</script>

<p>{rest.x} {y}</p>
