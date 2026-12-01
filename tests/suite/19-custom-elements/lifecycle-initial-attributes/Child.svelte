<svelte:options customElement={{ tag: 'ce-t-initial-attributes', props: { count: { type: 'Number' } } }} />

<script>
	let { a, b, count } = $props();
</script>

<p>{a} {b} {typeof count} {count}</p>
