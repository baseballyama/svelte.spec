<script>
	let attachment = $state.raw(() => () => {
		throw new Error('boom');
	});
</script>

<button onclick={() => (attachment = 1)}>change</button>
<svelte:boundary onerror={(e) => console.log('onerror', e.message)}>
	<p {@attach attachment}>content</p>
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
