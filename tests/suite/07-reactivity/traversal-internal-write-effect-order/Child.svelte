<script>
	let { item } = $props();
	$effect(() => {
		console.log('child:' + item);
	});
</script>
