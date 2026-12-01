<script>
	let n = $state(0);
	$effect.pre(() => {
		const v = n;
		console.log('pre ' + v);
		return () => console.log('teardown ' + v);
	});
</script>

<button onclick={() => n++}>inc</button>
