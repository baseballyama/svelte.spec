<script>
	let count = $state(0);
	const store = {
		get items() {
			count = 1;
			return [1, 2];
		}
	};
	// a component context makes the runes-mode check independent of legacy components loaded earlier (see the NOTE after state.unsafe-mutation.mode)
	$effect(() => {});
</script>

{#each store.items as item}
	<p>{item}</p>
{/each}
