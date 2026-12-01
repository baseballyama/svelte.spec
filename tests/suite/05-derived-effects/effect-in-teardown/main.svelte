<script>
	let n = $state(0);
	$effect(() => {
		n;
		return () => {
			console.log('teardown');
			$effect(() => {});
		};
	});
</script>

<button onclick={() => n++}>inc</button>
