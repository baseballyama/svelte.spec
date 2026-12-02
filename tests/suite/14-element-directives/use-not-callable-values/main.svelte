<script>
	const lib = { str: 'x', yes: true, obj: {} };
	function onerror(error) {
		console.log(error instanceof TypeError);
	}
</script>

<svelte:boundary {onerror}>
	<div use:lib.str></div>
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>
<svelte:boundary {onerror}>
	<div use:lib.yes={1}></div>
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>
<svelte:boundary {onerror}>
	<div use:lib.obj></div>
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>
