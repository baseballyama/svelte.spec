<script>
	let { a, ...rest } = $props();
	const show = (v) => JSON.stringify(v === undefined ? 'undefined' : typeof v === 'function' ? '[object]' : v);
</script>

<p>{show(rest.n)}</p>
<p>{show(rest.r)}</p>
<p>{show(rest.t)}</p>
<p>{show(rest.o)}</p>
<p>{show(rest.b)}</p>
<p>{show(rest.c)}</p>
<p>{show("c" in rest)}</p>
