<script>
	let b = $state(1n);
	$effect(() => {
		console.log('effect ' + b);
	});
</script>

<button onclick={() => (b = 1n)}>same</button>
<button onclick={() => b++}>inc</button>
<p>{b}</p>
