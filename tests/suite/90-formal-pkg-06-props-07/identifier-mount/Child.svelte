<script>
	let props = $props();
	const show = (v) => JSON.stringify(v === undefined ? 'undefined' : typeof v === 'function' ? '[object]' : v);
</script>

<p>{show(Object.keys(props))}</p>
<p>{show(Object.entries({ ...props }))}</p>
<p>{show(props.a)}</p>
<p>{show(props.b)}</p>
<p>{show(props.c)}</p>
<p>{show("c" in props)}</p>
