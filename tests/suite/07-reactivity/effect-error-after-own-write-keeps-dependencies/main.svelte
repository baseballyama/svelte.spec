<script>
	let a = $state(0);
	let b = $state(0);

	$effect(() => {
		console.log('run ' + a);
		b;
		if (a === 1) {
			b += 1;
			throw new Error('boom');
		}
	});
</script>

<button onclick={() => a++}>a</button>
<button onclick={() => b++}>b</button>
