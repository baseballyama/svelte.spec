<script>
	let { s } = $props();
	$effect(() => {
		if (s.n > 0) {
			s.show = 0;
			s.back = s.n;
		}
	});
</script>
