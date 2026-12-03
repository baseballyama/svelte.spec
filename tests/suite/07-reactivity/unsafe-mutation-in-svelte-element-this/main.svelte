<script>
	let count = $state(0);
	const store = {
		get tag() {
			count = 1;
			return 'p';
		}
	};
	// a component context makes the runes-mode check independent of legacy components loaded earlier (see the NOTE after state.unsafe-mutation.mode)
	$effect(() => {});
</script>

<svelte:element this={store.tag}>content</svelte:element>
