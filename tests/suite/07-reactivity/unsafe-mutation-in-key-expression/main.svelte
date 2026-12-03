<script>
	let count = $state(0);
	const store = {
		get key() {
			count = 1;
			return 'k';
		}
	};
	// a component context makes the runes-mode check independent of legacy components loaded earlier (see the NOTE after state.unsafe-mutation.mode)
	$effect(() => {});
</script>

{#key store.key}
	<p>keyed</p>
{/key}
