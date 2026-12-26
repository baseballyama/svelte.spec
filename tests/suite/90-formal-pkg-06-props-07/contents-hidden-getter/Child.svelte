<script>
	let { a, ...rest } = $props();
	const show = (v) => JSON.stringify(v === undefined ? 'undefined' : typeof v === 'function' ? '[object]' : v);
	const desc = (o, k) => { const d = Object.getOwnPropertyDescriptor(o, k); return d ? [typeof d.value === 'function' ? '[object]' : d.value, d.enumerable, d.configurable] : null; };
	const acts = [
		() => { console.log(show(rest.b)); },
		() => { console.log(show(rest.a)); console.log(show(desc(rest, "a"))); }
	];
	export function act() {
		acts.shift()();
	}
</script>

<p>{show("a" in rest)}</p>
<p>{show(rest.a)}</p>
<p>{show(desc(rest, "a"))}</p>
<p>{show(rest.c)}</p>
