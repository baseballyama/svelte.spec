<script>
	let a = $state(false);
	let b = $state(false);
	let c = $state(false);
	const d = $derived(a || b);
</script>

<button onclick={() => (c = true)}>c</button>
<button onclick={() => (a = true)}>a</button>
<button onclick={() => (b = true)}>b</button>
<button onclick={() => { a = false; b = false; c = false; }}>reset</button>
<p>{c && !d ? 'if' : 'else'}</p>
