<script>
	let n = $state(0);
	let handler = $state((e) => console.log('first'));
	function check(v) {
		if (v > 0) throw new Error('x');
		return v;
	}
</script>

<svelte:boundary onerror={handler}>
	<p>{check(n)}</p>
</svelte:boundary>
<button onclick={() => (handler = () => console.log('second'))}>swap</button>
<button onclick={() => n++}>fail</button>
