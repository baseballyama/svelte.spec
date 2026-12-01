<script>
	let a = $state(0);
	let b = $state(0);
	let go = $state(false);
	$effect(() => {
		if (go) a = b + 1;
	});
	$effect(() => {
		if (go) b = a + 1;
	});
</script>

<button onclick={() => (go = true)}>go</button>
