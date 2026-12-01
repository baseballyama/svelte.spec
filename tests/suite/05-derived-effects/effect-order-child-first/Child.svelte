<script>
	let { name, n } = $props();
	$effect(() => {
		console.log(name + ' ' + n);
	});
</script>
