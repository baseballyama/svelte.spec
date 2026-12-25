<script>
	let { C } = $props();
	const d = $derived(1);
</script>

<C let:item={{ a, b: [c, ...r] }}><button onclick={() => d++}>{a}{c}{r}</button></C>
