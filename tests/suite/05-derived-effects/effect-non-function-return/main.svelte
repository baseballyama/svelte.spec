<script>
	let n = $state(0);
	$effect(() => {
		n;
		return 42;
	});
	$effect(async () => {
		console.log('async', n);
	});
</script>

<button onclick={() => n++}>inc</button>
