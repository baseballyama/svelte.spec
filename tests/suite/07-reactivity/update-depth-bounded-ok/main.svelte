<script>
	let count = $state(0);
	let go = $state(false);
	$effect(() => {
		if (go && count < 900) count += 1;
	});
</script>

<button onclick={() => (go = true)}>go</button>
<p>{count}</p>
