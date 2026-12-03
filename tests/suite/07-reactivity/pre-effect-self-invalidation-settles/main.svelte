<script>
	let count = $state(0);
	let go = $state(false);
	$effect.pre(() => {
		if (!go) return;
		console.log('pre ' + count);
		if (count < 3) count++;
	});
</script>

<button onclick={() => (go = true)}>go</button>
<p>{count}</p>
