<script>
	let n = $state(0);
	let a = $derived(n);
	let b = $derived.by(() => {
		a = 5;
		return n;
	});
</script>

<button onclick={() => b}>read</button>
