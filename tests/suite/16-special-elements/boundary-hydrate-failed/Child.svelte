<script>
	let { check, record = () => {} } = $props();
</script>

<svelte:boundary
	onerror={(e, reset) => {
		console.log(['onerror', e.message, typeof e.when, 'gone' in e, typeof reset]);
		record('onerror', reset);
	}}
>
	<p>{check()}</p>
	{#snippet failed(e, reset)}<p>failed {e.message}</p><button onclick={reset}>reset</button>{record('failed', reset)}{/snippet}
</svelte:boundary>
