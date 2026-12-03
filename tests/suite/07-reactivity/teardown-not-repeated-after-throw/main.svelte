<script>
	let c = $state(0);
	$effect(() => {
		const n = c;
		console.log('run ' + n);
		if (n === 1) throw new Error('boom');
		return () => console.log('teardown of run ' + n);
	});
</script>

<button onclick={() => c++}>inc</button>
