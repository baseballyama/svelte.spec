<script>
	let { a, ...rest } = $props();
	const show = (v) => JSON.stringify(v === undefined ? 'undefined' : typeof v === 'function' ? '[object]' : v);
</script>

<p>{show(Object.keys(rest))}</p>
<p>{show(rest.b)}</p>
<p>{show(rest.c)}</p>
<p>{show("c" in rest)}</p>
