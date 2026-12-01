<script>
	let { n, s } = $props();
	$effect(() => {
		s.w = n;
	});
</script>
