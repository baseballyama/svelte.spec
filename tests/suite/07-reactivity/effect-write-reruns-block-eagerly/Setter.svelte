<script>
	let { n, s } = $props();
	$effect(() => {
		console.log('A ' + n);
		if (n > 0) s.show = false;
	});
</script>
