<script>
	let { promise } = $props();
	let bad = $state(false);
	function check() {
		if (bad) throw new Error('expected');
		return 'waiting';
	}
</script>

<button onclick={() => (bad = true)}>fail</button>
<svelte:boundary onerror={(e) => console.log('outer ' + e.message)}>
	<svelte:boundary onerror={(e) => console.log('inner ' + e.message)}>
		<p>{await promise()}</p>
		{#snippet pending()}<i>{check()}</i>{/snippet}
		{#snippet failed()}<b>inner</b>{/snippet}
	</svelte:boundary>
	{#snippet failed()}<b>outer</b>{/snippet}
</svelte:boundary>
