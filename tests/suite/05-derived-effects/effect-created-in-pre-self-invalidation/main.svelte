<script>
	let p = $state(0);
	let n = $state(0);

	$effect.pre(() => {
		p;
		$effect(() => {
			console.log('A' + n);
			if (n < p) n += 1;
		});
	});
	$effect(() => {
		p;
		console.log('B' + n);
	});
</script>

<button onclick={() => (p = 1)}>go</button>
