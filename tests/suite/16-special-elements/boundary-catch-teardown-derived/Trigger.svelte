<script>
	let { getValue } = $props();
	$effect(() => {
		return () => {
			getValue();
		};
	});
</script>

<span>trigger</span>
