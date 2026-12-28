<script>
	let o = { n: 1, in: { m: 'x' } };
	let other = 7;
	const c = [1, 2];
</script>

<button onclick={() => (o.n = o.n + 1)}>a</button>
<button onclick={() => { o.in.m += 'y'; c[1] = 9; }}>b</button>
<button onclick={() => (other = 8)}>c</button>
<p>{o.n}</p>
<p>{o.in.m}</p>
<p>{c[1]}</p>
<p>{other}</p>
