<script>
	let count = $state(0);
	let doubled = $derived.by(() => {
		count += 1;
		return count * 2;
	});
	// a component context makes the runes-mode check independent of legacy components loaded earlier (see the NOTE after state.unsafe-mutation.mode)
	$effect(() => {});
</script>

<p>{doubled}</p>
