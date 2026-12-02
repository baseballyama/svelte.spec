<script>
	let resolveOuter, resolveInner;
	const inner = new Promise((r) => (resolveInner = r));
	const outer = new Promise((r) => (resolveOuter = r));
</script>

<button onclick={() => resolveOuter(inner)}>outer</button>
<button onclick={() => resolveInner('x')}>inner</button>
<button onclick={() => resolveOuter({ inner })}>wrapped</button>
<output>{#await outer}<i>outer…</i>{:then { inner: p }}{#await p}<i>inner…</i>{:then v}<b>{v}</b>{/await}{/await}</output>
