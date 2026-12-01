<script>
	let count = $state(0);
	let even = $state(true);
	let odd = $derived.by(() => {
		even = count % 2 === 0;
		return !even;
	});
	// a component context makes the runes-mode check independent of legacy components loaded earlier (see the NOTE after state.unsafe-mutation.mode)
	$effect(() => {});
</script>

<p>{odd}</p>
