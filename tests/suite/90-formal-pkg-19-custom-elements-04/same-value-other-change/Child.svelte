<svelte:options customElement={{ tag: 'ce-f-p1904-same-value-other-change', props: { on: { reflect: true, type: "Boolean" }, n: { reflect: true, type: "Number" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = [];
</script>

<script>
	let { on, n, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'on') on = value;
		if (name === 'n') n = value;
	}
</script>

<i>{id}</i><p>{'on=' + show(on) + '|' + 'n=' + show(n)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
