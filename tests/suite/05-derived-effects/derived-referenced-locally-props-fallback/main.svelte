<script>
	const d = $derived(1);
	let { a = d, b = d + 1 } = $props();
	const { c = d } = {};
</script>

<p>{a} {b} {c}</p>
