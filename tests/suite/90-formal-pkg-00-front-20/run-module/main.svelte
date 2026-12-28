<script module>
	let m = 1;
</script>

<script>
	let n = m;
	const same = (x) => x;
</script>

<button on:click={() => (m = 5)}>a</button>
<button on:click={() => (n = m)}>b</button>
<p>{same(m)}</p>
<p>{n}</p>
