<script>
	import Effect from './Effect.svelte';

	function t(node) {
		return { duration: 100 };
	}

	let show = $state(true);
</script>

<button onclick={() => (show = false)}>hide</button>

<svelte:boundary>
	<Effect />

	{#if show}
		<p transition:t>{await new Promise(() => {})}</p>
	{/if}

	{#snippet pending()}
		<p>pending</p>
	{/snippet}
</svelte:boundary>
