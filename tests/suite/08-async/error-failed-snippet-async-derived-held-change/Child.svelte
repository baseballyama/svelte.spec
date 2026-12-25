<script>
	let { status } = $props();
	const label = $derived(status === 1 ? await Promise.resolve('new') : 'old');
</script>

<p>{status} {label}</p>
