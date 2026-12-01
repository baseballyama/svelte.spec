<script>
	let n = $state(1);
	const get = (v) => Promise.resolve(v);
</script>

<button onclick={() => n++}>inc</button>
{const x = await get(n * 2)}
{let y = $derived(await get(n * 3))}
<p>{x} {y} {n}</p>
