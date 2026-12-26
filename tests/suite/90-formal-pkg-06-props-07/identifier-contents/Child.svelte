<script>
	let props = $props();
	const show = (v) => JSON.stringify(v === undefined ? 'undefined' : typeof v === 'function' ? '[object]' : v);
	const desc = (o, k) => { const d = Object.getOwnPropertyDescriptor(o, k); return d ? [typeof d.value === 'function' ? '[object]' : d.value, d.enumerable, d.configurable] : null; };
</script>

<p>{show(Object.keys(props))}</p>
<p>{show(Object.entries({ ...props }))}</p>
<p>{show(props.z)}</p>
<p>{show("z" in props)}</p>
<p>{show(desc(props, "z"))}</p>
<p>{show(props.a)}</p>
<p>{show("a" in props)}</p>
<p>{show(desc(props, "a"))}</p>
<p>{show(props.f)}</p>
<p>{show("f" in props)}</p>
<p>{show(desc(props, "f"))}</p>
<p>{show(props.e)}</p>
<p>{show("e" in props)}</p>
<p>{show(desc(props, "e"))}</p>
<p>{show(props["c-d"])}</p>
<p>{show("c-d" in props)}</p>
<p>{show(desc(props, "c-d"))}</p>
<p>{show(props["$a"])}</p>
<p>{show("$a" in props)}</p>
<p>{show(desc(props, "$a"))}</p>
<p>{show(props.other)}</p>
<p>{show("other" in props)}</p>
<p>{show(desc(props, "other"))}</p>
