<svelte:options customElement={{ tag: 'ce-t-reflect-update', props: { count: { reflect: true, type: 'Number' } } }} />

<script>
	let { count = 0 } = $props();
</script>

<button onclick={() => count++}>{count}</button>
