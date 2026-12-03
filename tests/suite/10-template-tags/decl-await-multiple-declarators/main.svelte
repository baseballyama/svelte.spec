<script>
	let n = $state(1);
	const get = (v) => Promise.resolve(v);
</script>

<button onclick={() => n++}>inc</button>
{const x = await get(n), y = x + 10}
{let a = await get('a'), b = await get('b')}
<p>{x} {y} {a}{b} {n}</p>
