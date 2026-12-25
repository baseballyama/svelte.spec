<script>
	let release;
	const p = new Promise((fulfil) => (release = () => fulfil('a')));
</script>

<button onclick={() => release()}>resolve</button>

<svelte:boundary>
	<b>{await p}</b>
	{#snippet pending()}<i>{$effect.pending()}</i>{/snippet}
</svelte:boundary>
