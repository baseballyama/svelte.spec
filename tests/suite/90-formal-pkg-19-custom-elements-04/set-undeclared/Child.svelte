<svelte:options customElement={{ tag: 'ce-f-p1904-set-undeclared', props: { x: { reflect: true }, y: { type: "Boolean" }, z: {} } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["x","y","z"];
</script>

<script>
	let { n = 0, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'n') n = value;
	}
</script>

<i>{id}</i><p>{'n=' + show(n)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
