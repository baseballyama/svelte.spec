<script>
	let ok = $state(true);
	function throwError() {
		throw new Error();
	}
	function throwErrorOnUpdate() {
		if (ok) return 'OK';
		throwError();
	}
</script>

<svelte:boundary>
	{@const result = throwError()}
	<div>{result}</div>
	{#snippet failed()}<p>BOOM</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	{@const result = throwErrorOnUpdate()}
	<div>{result}</div>
	{#snippet failed()}<p>BOOM</p>{/snippet}
</svelte:boundary>
<button onclick={() => (ok = false)}>break</button>
