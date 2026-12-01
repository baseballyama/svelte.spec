<script>
	let value = $state(0);
	let other = $state(0);
	$effect(() => {
		value = 10;
		console.log('run ' + other);
	});
</script>

<button onclick={() => other++}>other</button>
