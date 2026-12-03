<script>
	let count = $state(0);
	const store = {
		get promise() {
			count = 1;
			return Promise.resolve(1);
		}
	};
	// a component context makes the runes-mode check independent of legacy components loaded earlier (see the NOTE after state.unsafe-mutation.mode)
	$effect(() => {});
</script>

{#await store.promise then value}
	<p>{value}</p>
{/await}
