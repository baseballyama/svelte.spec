<script>
	let fails = true;
	let reset;
	function check() {
		console.log('render');
		if (fails) throw new Error('x');
		return 'ok';
	}
</script>

<svelte:boundary onerror={(e, r) => (reset = r)}>
	<p>{check()}</p>
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>
<button
	onclick={() => {
		fails = false;
		reset();
		reset();
	}}>reset twice</button
>
