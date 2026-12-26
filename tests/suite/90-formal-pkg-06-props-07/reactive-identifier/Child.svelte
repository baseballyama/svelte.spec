<script>
	let props = $props();
	const show = (v) => JSON.stringify(v === undefined ? 'undefined' : typeof v === 'function' ? '[object]' : v);
</script>

<p>{show(props.n)}</p>
<p>{show(props.r)}</p>
<p>{show(props.t)}</p>
<p>{show(props.o)}</p>
<p>{show(props.b)}</p>
<p>{show(props.c)}</p>
<p>{show("c" in props)}</p>
