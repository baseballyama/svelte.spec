<script>
	let count = $state(0);
	const store = {
		get snippet() {
			count = 1;
			return content;
		}
	};
	// a component context makes the runes-mode check independent of legacy components loaded earlier (see the NOTE after state.unsafe-mutation.mode)
	$effect(() => {});
</script>

{#snippet content()}
	<p>content</p>
{/snippet}

{@render store.snippet()}
