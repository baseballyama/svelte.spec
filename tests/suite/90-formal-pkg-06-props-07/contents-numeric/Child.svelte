<script>
	let { 1: k0, "2": k1, 0x10: k2, ...rest } = $props();
	const show = (v) => JSON.stringify(v === undefined ? 'undefined' : typeof v === 'function' ? '[object]' : v);
</script>

<p>{show(Object.keys(rest))}</p>
<p>{show(rest["1"])}</p>
<p>{show("1" in rest)}</p>
<p>{show(rest["2"])}</p>
<p>{show("2" in rest)}</p>
<p>{show(rest["3"])}</p>
<p>{show("3" in rest)}</p>
<p>{show(rest["16"])}</p>
<p>{show("16" in rest)}</p>
<p>{show(rest["0x10"])}</p>
<p>{show("0x10" in rest)}</p>
<p>{show(rest.x)}</p>
<p>{show("x" in rest)}</p>
