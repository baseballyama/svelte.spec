<script>
	const requests = (globalThis.__requests = {});
	const q = (key) => {
		console.log(key);
		return new Promise((fulfil) => (requests[key] = fulfil));
	};

	let s = $state(0);
	let a = $derived(await q('a:' + s));
</script>

<button onclick={() => (s += 1)}>next</button>
<p>{await q('b:' + a)} {await q('c:' + s)}</p>
