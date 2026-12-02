<script>
	let showRef = $state(false);
	let showParams = $state(false);
	let showOut = $state(true);
	/** @type {any} */
	const bad = null;

	function t(node) {
		return {};
	}

	/** @param {string} where */
	function boom(where) {
		throw new Error(`params ${where}`);
	}
</script>

<button onclick={() => (showRef = true)}>ref</button>
<button onclick={() => (showParams = true)}>params</button>
<button onclick={() => (showOut = false)}>out</button>

<svelte:boundary onerror={(e) => console.log(`caught ${e instanceof TypeError ? 'TypeError' : e.message}`)}>
	{#if showRef}<p in:bad.fn></p>{/if}
	{#snippet failed()}<i>ref failed</i>{/snippet}
</svelte:boundary>

<svelte:boundary onerror={(e) => console.log(`caught ${e.message}`)}>
	{#if showParams}<p in:t={boom('in')}></p>{/if}
	{#snippet failed()}<i>params failed</i>{/snippet}
</svelte:boundary>

<svelte:boundary onerror={(e) => console.log(`caught ${e.message}`)}>
	{#if showOut}<p out:t={boom('out')}></p>{/if}
	{#snippet failed()}<i>out failed</i>{/snippet}
</svelte:boundary>
