<script>
	let props = $props();
	const show = (v) => JSON.stringify(v === undefined ? 'undefined' : typeof v === 'function' ? '[object]' : v);
	const desc = (o, k) => { const d = Object.getOwnPropertyDescriptor(o, k); return d ? [typeof d.value === 'function' ? '[object]' : d.value, d.enumerable, d.configurable] : null; };
</script>

<p>{show(Object.keys(props))}</p>
<p>{show(props.children)}</p>
<p>{show("children" in props)}</p>
<p>{show(desc(props, "children"))}</p>
<p>{show(props.b)}</p>
