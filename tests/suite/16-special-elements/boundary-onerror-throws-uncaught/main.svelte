<script>
	let n = $state(0);
	function check(v) {
		if (v > 0) throw new Error('x');
		return v;
	}
</script>

<svelte:boundary
	onerror={() => {
		const error = new Error('from onerror');
		error.code = 'spec_onerror_error';
		throw error;
	}}
>
	<p>{check(n)}</p>
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>
<button onclick={() => n++}>inc</button>
