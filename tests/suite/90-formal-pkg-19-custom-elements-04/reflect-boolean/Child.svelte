<svelte:options customElement={{ tag: 'ce-f-p1904-reflect-boolean', props: { on: { attribute: "data-on", reflect: true, type: "Boolean" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = [];
</script>

<script>
	let { on, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'on') on = value;
	}
</script>

<i>{id}</i><p>{'on=' + show(on)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
