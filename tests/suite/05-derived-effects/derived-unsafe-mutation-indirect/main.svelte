<script>
	let count = $state(0);
	let other = $state(0);
	function bump() {
		other++;
	}
	let d = $derived.by(() => {
		bump();
		return count;
	});
	// a component context makes the runes-mode check independent of legacy components loaded earlier (see the NOTE after state.unsafe-mutation.mode)
	$effect(() => {});
</script>

<button onclick={() => d}>read</button>
