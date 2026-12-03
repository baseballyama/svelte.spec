<script>
	let a = $state(0);
	let b = $state(0);
	$effect(() => {
		console.log('run ' + a + ' ' + b);
		return () => {
			b = a * 10;
		};
	});
</script>

<button onclick={() => a++}>a</button>
