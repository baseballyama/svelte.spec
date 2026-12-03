<script>
	let { value } = $props();
	$effect(() => {
		console.log('sibling:' + value);
	});
</script>
