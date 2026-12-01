<script>
	let a = $state(0);
	let b = $state(0);
	$effect(async () => {
		const x = a;
		await Promise.resolve();
		console.log(x, b);
	});
</script>

<button onclick={() => a++}>a</button>
<button onclick={() => b++}>b</button>
