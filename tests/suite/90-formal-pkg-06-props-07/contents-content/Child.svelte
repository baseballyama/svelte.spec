<script>
	let { a, ...rest } = $props();
	const show = (v) => JSON.stringify(v === undefined ? 'undefined' : typeof v === 'function' ? '[object]' : v);
	const desc = (o, k) => { const d = Object.getOwnPropertyDescriptor(o, k); return d ? [typeof d.value === 'function' ? '[object]' : d.value, d.enumerable, d.configurable] : null; };
</script>

<p>{show(Object.keys(rest))}</p>
<p>{show(rest.children)}</p>
<p>{show(rest.s)}</p>
<p>{show(rest.b)}</p>
<p>{show(rest["$$slots"])}</p>
<p>{show("$$slots" in rest)}</p>
<p>{show(desc(rest, "$$slots"))}</p>
<p>{show(rest["$$events"])}</p>
<p>{show("$$events" in rest)}</p>
<p>{show(desc(rest, "$$events"))}</p>
<p>{show(rest["$$legacy"])}</p>
<p>{show("$$legacy" in rest)}</p>
<p>{show(desc(rest, "$$legacy"))}</p>
