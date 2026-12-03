<script>
	let go = $state(false);
	let count = $state(0);
	$effect(() => {
		if (go) count += 1;
	});
</script>

<button onclick={() => (go = true)}>go</button>
