<script>
	let n = $state(0);
	let saved;
	function check(v) {
		if (v === 1) throw new Error('x');
		return v;
	}
</script>

<svelte:boundary
	onerror={(e, reset) => {
		saved = reset;
		throw new Error('from onerror');
	}}
>
	<p>{check(n)}</p>
</svelte:boundary>
<button onclick={() => n++}>inc</button>
<button
	onclick={() => {
		n++;
		saved();
	}}>reset</button
>
