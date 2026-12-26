<script>
	let { a, ...rest } = $props();
	const show = (v) => JSON.stringify(v === undefined ? 'undefined' : typeof v === 'function' ? '[object]' : v);
	const desc = (o, k) => { const d = Object.getOwnPropertyDescriptor(o, k); return d ? [typeof d.value === 'function' ? '[object]' : d.value, d.enumerable, d.configurable] : null; };
</script>

<p>{show(Object.keys(rest))}</p>
<p>{show(rest.children)}</p>
<p>{show("children" in rest)}</p>
<p>{show(desc(rest, "children"))}</p>
<p>{show(rest.b)}</p>
