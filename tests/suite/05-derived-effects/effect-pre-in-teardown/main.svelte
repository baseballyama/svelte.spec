<script>
	let n = $state(0);
	$effect.pre(() => {
		n;
		return () => {
			console.log('teardown');
			$effect.pre(() => {});
		};
	});
</script>

<button onclick={() => n++}>inc</button>
