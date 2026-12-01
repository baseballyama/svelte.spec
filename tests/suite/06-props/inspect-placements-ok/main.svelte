<script>
	let count = $state(0);
	$inspect(count);
	$effect(() => {
		$inspect(count).with(() => {});
	});
	function later() {
		$inspect(count);
	}
</script>

<button onclick={later}>{count}</button>
