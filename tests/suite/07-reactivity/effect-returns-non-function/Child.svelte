<script>
	let { n } = $props();
	$effect(() => {
		console.log('run ' + n);
		return n === 0 ? 42 : { then() {} };
	});
</script>
