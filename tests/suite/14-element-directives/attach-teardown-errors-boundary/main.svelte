<script>
	let on = $state(true);

	const fails = (name) => () => () => {
		console.log('cleanup ' + name);
		throw new Error(name);
	};
</script>

<button onclick={() => (on = false)}>off</button>
<svelte:boundary onerror={(e) => console.log('onerror ' + e.message)}>
	{#if on}
		<p {@attach fails('a')} {@attach fails('b')}></p>
	{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
