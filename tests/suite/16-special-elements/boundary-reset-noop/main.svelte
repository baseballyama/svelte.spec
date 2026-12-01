<script>
	let fails = true;
	let reset;
	function check() {
		if (fails) throw new Error('x');
		return 'ok';
	}
</script>

<svelte:boundary onerror={(e, r) => (reset = r)}>
	<p>{check()}</p>
</svelte:boundary>
<button
	onclick={() => {
		fails = false;
		reset();
		reset();
	}}>reset twice</button
>
