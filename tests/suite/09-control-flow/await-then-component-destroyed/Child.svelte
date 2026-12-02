<script>
	let { v } = $props();
	$effect(() => {
		console.log('mount');
		return () => console.log('destroy');
	});
</script>

<b>{v}</b>
