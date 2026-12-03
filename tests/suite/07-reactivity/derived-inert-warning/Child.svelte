<script>
	let { shared, register } = $props();
	let doubled = $derived(shared.count * 2);
	register(() => doubled);
</script>

<p>{doubled}</p>
