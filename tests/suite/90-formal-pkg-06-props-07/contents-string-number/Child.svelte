<script>
	let { "1": k0, ...rest } = $props();
	const show = (v) => JSON.stringify(v === undefined ? 'undefined' : typeof v === 'function' ? '[object]' : v);
</script>

<p>{show(Object.keys(rest))}</p>
<p>{show(rest["1"])}</p>
<p>{show("1" in rest)}</p>
<p>{show(rest["2"])}</p>
<p>{show("2" in rest)}</p>
<p>{show(rest.x)}</p>
<p>{show("x" in rest)}</p>
