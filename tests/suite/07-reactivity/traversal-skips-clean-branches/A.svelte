<script>
	let { n, set } = $props();
	$effect.pre(() => {
		console.log('A pre ' + n);
		set(n * 10);
	});
</script>
