<svelte:options customElement={{ tag: 'ce-f-p1903-record-bindable', props: { n: { reflect: true, type: "Number" }, m: { reflect: true, type: "Number" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = [];
</script>

<script>
	let { n = $bindable(), m, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'n') n = value;
		if (name === 'm') m = value;
	}
</script>

<i>{id}</i><p>{'n=' + show(n) + '|' + 'm=' + show(m)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
