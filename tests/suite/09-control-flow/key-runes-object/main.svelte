<script>
	const inner = Symbol();
	let outer = $state({ inner, x: 1 });
	let obj = $state({ x: 1 });
</script>

<button onclick={() => (outer = { inner, x: 2 })}>new outer</button>
<button onclick={() => obj.x++}>mutate</button>
<button onclick={() => (obj = { x: obj.x })}>replace</button>
<p>{#key outer.inner}<span>{outer.x}</span>{/key}</p>
<p>{#key obj}<b>{obj.x}</b>{/key}</p>
