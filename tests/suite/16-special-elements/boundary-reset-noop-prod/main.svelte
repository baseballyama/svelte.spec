<script>
	let reset;
	function fail() {
		throw new Error('x');
	}
</script>

<svelte:boundary onerror={(e, r) => (reset = r)}>
	{fail()}
</svelte:boundary>
<button onclick={() => { try { reset(); } catch {} reset(); }}>reset twice</button>
