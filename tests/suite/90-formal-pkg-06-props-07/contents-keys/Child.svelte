<script>
	let { a, b: k1, "c-d": k2, absent, ...rest } = $props();
	const show = (v) => JSON.stringify(v === undefined ? 'undefined' : typeof v === 'function' ? '[object]' : v);
	const desc = (o, k) => { const d = Object.getOwnPropertyDescriptor(o, k); return d ? [typeof d.value === 'function' ? '[object]' : d.value, d.enumerable, d.configurable] : null; };
</script>

<p>{show(Object.keys(rest))}</p>
<p>{show(Object.entries({ ...rest }))}</p>
<p>{show(rest.z)}</p>
<p>{show("z" in rest)}</p>
<p>{show(desc(rest, "z"))}</p>
<p>{show(rest.a)}</p>
<p>{show("a" in rest)}</p>
<p>{show(desc(rest, "a"))}</p>
<p>{show(rest.f)}</p>
<p>{show("f" in rest)}</p>
<p>{show(desc(rest, "f"))}</p>
<p>{show(rest.e)}</p>
<p>{show("e" in rest)}</p>
<p>{show(desc(rest, "e"))}</p>
<p>{show(rest["c-d"])}</p>
<p>{show("c-d" in rest)}</p>
<p>{show(desc(rest, "c-d"))}</p>
<p>{show(rest.b)}</p>
<p>{show("b" in rest)}</p>
<p>{show(desc(rest, "b"))}</p>
<p>{show(rest["e-f"])}</p>
<p>{show("e-f" in rest)}</p>
<p>{show(desc(rest, "e-f"))}</p>
<p>{show(rest.g)}</p>
<p>{show("g" in rest)}</p>
<p>{show(desc(rest, "g"))}</p>
<p>{show(rest.absent)}</p>
<p>{show("absent" in rest)}</p>
<p>{show(desc(rest, "absent"))}</p>
<p>{show(rest.other)}</p>
<p>{show("other" in rest)}</p>
<p>{show(desc(rest, "other"))}</p>
