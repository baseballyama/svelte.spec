<script>
	let count = $state(0);
	let other = $state(0);
	$effect(() => {
		other;
		console.log('effect');
		setTimeout(() => console.log('timeout ' + count));
		Promise.resolve().then(() => console.log('then ' + count));
	});
	$effect.root(() => {
		console.log('root ' + count);
	});
</script>

<button onclick={() => count++}>inc</button>
