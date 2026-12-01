<script>
	let a = $state(0);
	let b = $state(0);
	$effect(() => {
		console.log('E1 a=' + a);
		b = a * 10;
	});
	$effect(() => {
		console.log('E2 b=' + b);
	});
	$effect(() => {
		console.log('E3 a=' + a);
	});
</script>

<button onclick={() => a++}>inc</button>
