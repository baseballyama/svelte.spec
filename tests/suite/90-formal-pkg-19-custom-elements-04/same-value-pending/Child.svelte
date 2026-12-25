<svelte:options customElement={{ tag: 'ce-f-p1904-same-value-pending', props: { n: { reflect: true, type: "Number" }, free: { type: "Number" }, extra: {} } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["extra"];
</script>

<script>
	let { n, free, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'n') n = value;
		if (name === 'free') free = value;
	}
</script>

<i>{id}</i><p>{'n=' + show(n) + '|' + 'free=' + show(free)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
