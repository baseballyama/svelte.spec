<script>
	let a = $state(0);
	let b = $state(0);
	$effect.pre(() => {
		console.log('pre b ' + b);
	});
	$effect(() => {
		console.log('user a ' + a);
		if (a === 1) b = 1;
	});
	$effect(() => {
		console.log('user2 a ' + a);
	});
</script>

<button onclick={() => a++}>inc</button>
