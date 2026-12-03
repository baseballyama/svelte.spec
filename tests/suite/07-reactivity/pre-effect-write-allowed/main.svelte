<script>
	let count = $state(0);
	let copy = $state(0);
	$effect.pre(() => {
		copy = count * 10;
	});
	$effect(() => {
		console.log('effect ' + copy);
	});
</script>

<button onclick={() => count++}>inc</button>
<p>{copy}</p>
