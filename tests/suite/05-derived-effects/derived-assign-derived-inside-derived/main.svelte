<script>
	let n = $state(0);
	let a = $derived(n);
	let b = $derived.by(() => {
		a = 5;
		return n;
	});
	// a component context makes the runes-mode check independent of legacy components loaded earlier (see the NOTE after state.unsafe-mutation.mode)
	$effect(() => {});
</script>

<button onclick={() => b}>read</button>
