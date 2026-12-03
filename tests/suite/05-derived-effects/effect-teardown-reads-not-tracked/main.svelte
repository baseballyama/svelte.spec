<script>
	let a = $state(0);
	let x = $state(0);

	$effect(() => {
		console.log('run ' + a);
		return () => console.log('teardown x=' + x);
	});
</script>

<button onclick={() => a++}>a</button>
<button onclick={() => x++}>x</button>
