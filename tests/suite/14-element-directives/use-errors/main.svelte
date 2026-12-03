<script>
	const missing = undefined;
	function throws() {
		throw new RangeError('action');
	}
	const a = () => console.log('called');
	function boom() {
		throw new EvalError('parameter');
	}
	function onerror(error) {
		console.log(error.constructor.name);
	}
</script>

<svelte:boundary {onerror}>
	<div use:missing.b></div>
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>
<svelte:boundary {onerror}>
	<div use:throws={1}></div>
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>
<svelte:boundary {onerror}>
	<div use:a={boom()}></div>
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>
