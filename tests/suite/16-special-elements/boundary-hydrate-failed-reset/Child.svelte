<script>
	let { check } = $props();
</script>

<svelte:boundary onerror={(e) => console.log('onerror ' + e.message)}>
	<p>{check()}</p>
	{#snippet failed(e, reset)}<p>failed {e.message}</p><button onclick={reset}>reset</button>{/snippet}
</svelte:boundary>
