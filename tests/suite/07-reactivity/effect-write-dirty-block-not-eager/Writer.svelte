<script>
	let { s } = $props();
	$effect(() => {
		console.log('writer ' + s.n);
		if (s.n > 0) s.show = 0;
	});
</script>
