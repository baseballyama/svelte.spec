<svelte:options customElement={{ tag: 'ce-t-reconnect-reflected', props: { count: { reflect: true, type: 'Number' } } }} />

<script>
	let { count = 0 } = $props();
</script>

<button onclick={() => (count = 7)}>{count}</button>
