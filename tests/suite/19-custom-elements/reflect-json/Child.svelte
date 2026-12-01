<svelte:options customElement={{ tag: 'ce-t-reflect-json', props: { o: { reflect: true, type: 'Object' }, list: { reflect: true, type: 'Array' } } }} />

<script>
	let { o = { a: 1 }, list = [1, 'b'] } = $props();
</script>

<p>{o.a}</p>
