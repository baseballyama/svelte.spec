<script>
	let count = $state(0);
	$effect(() => {
		console.log('effect ' + count);
	});
	$effect.pre(() => {
		console.log('pre ' + count);
	});
</script>

<button onclick={() => { count++; console.log('after write'); }}>inc</button>
<p>{count}</p>
