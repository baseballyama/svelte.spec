<script>
	let { id, v } = $props();
	$effect(() => {
		console.log(id + ':' + v);
	});
</script>
