<script>
	const nested = {
		get fallback_value() {
			console.log('nested.fallback_value');
			return 1;
		}
	};
	const fallback_fn = () => {
		console.log('fallback_fn');
		return 1;
	};

	const { p2 = nested.fallback_value, p3 = fallback_fn(), p6 = nested.fallback_value, p7 = fallback_fn() } = $props();
</script>

<p>{p2} {p3} {p6} {p7}</p>
