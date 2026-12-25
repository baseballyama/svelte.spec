<script>
	let { view = $bindable(), label } = $props();

	$effect(() => {
		view = label;
		return () => {
			view = undefined;
		};
	});
</script>

<span>{label}</span>
