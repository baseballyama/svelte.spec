<script>
	let a = $state(1);
	let b = $state(10);
	const get = (v) => Promise.resolve(v);
	const add = (x, y) => Promise.resolve(x + y);
</script>

<button onclick={() => a++}>a</button>
<button onclick={() => b++}>b</button>

<output>{await add(await get(a), await get(b))} {(await get(a)) * (await get(b))}</output>
