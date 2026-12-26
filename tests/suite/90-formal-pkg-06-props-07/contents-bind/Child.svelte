<script>
	let { b, ...rest } = $props();
	const show = (v) => JSON.stringify(v === undefined ? 'undefined' : typeof v === 'function' ? '[object]' : v);
</script>

<p>{show(Object.keys(rest))}</p>
<p>{show(Object.entries({ ...rest }))}</p>
<p>{show(rest.value)}</p>
<p>{show(rest.b)}</p>
<p>{show("b" in rest)}</p>
