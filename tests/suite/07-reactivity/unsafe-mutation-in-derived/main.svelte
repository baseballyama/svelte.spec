<script>
	let count = $state(0);
	let other = $state(0);
	let d = $derived.by(() => {
		other = count;
		return count;
	});
	// a component context makes the runes-mode check independent of legacy components loaded earlier (see the NOTE after state.unsafe-mutation.mode)
	$effect(() => {});
</script>

<p>{d}</p>
