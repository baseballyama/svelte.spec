<svelte:options customElement={{ tag: 'ce-f-p1903-type-boolean-absent', props: { on: { type: "Boolean" }, off: { type: "Boolean" }, bare: { type: "Boolean" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = [];
</script>

<script>
	let { on = true, off = "f", bare, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'on') on = value;
		if (name === 'off') off = value;
		if (name === 'bare') bare = value;
	}
</script>

<i>{id}</i><p>{'on=' + show(on) + '|' + 'off=' + show(off) + '|' + 'bare=' + show(bare)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
