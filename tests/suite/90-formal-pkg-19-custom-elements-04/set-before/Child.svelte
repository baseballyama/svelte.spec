<svelte:options customElement={{ tag: 'ce-f-p1904-set-before', props: { a: { type: "Number" }, b: { type: "Boolean" }, c: {} } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["c"];
</script>

<script>
	let { a = 3, b, d = $bindable(), e = "f", ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'a') a = value;
		if (name === 'b') b = value;
		if (name === 'd') d = value;
		if (name === 'e') e = value;
	}
</script>

<i>{id}</i><p>{'a=' + show(a) + '|' + 'b=' + show(b) + '|' + 'd=' + show(d) + '|' + 'e=' + show(e)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
