<script>
	let { s } = $props();
	$effect.pre(() => {
		if (s.n > 0) s.show = 2;
	});
</script>
