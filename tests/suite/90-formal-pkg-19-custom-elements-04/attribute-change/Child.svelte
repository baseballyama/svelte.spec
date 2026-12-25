<svelte:options customElement={{ tag: 'ce-f-p1904-attribute-change', props: { s: { type: "String" }, n: { type: "Number" }, b: { type: "Boolean" }, l: { type: "Array" }, o: { type: "Object" }, u: {}, r: {} } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["r"];
</script>

<script>
	let { s = "f", n = 3, b = "f", l = 4, o = 5, u = $bindable("g"), ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 's') s = value;
		if (name === 'n') n = value;
		if (name === 'b') b = value;
		if (name === 'l') l = value;
		if (name === 'o') o = value;
		if (name === 'u') u = value;
	}
</script>

<i>{id}</i><p>{'s=' + show(s) + '|' + 'n=' + show(n) + '|' + 'b=' + show(b) + '|' + 'l=' + show(l) + '|' + 'o=' + show(o) + '|' + 'u=' + show(u)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
