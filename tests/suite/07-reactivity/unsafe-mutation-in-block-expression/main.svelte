<script>
	let count = $state(0);
	// a component context makes the runes-mode check independent of legacy components loaded earlier (see the NOTE after state.unsafe-mutation.mode)
	$effect(() => {});
</script>

{#if count++ >= 0}
	<p>yes</p>
{/if}
