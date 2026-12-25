<svelte:options customElement={{ tag: 'ce-f-p1903-set-boolean', props: { a: { reflect: true, type: "Boolean" }, b: { type: "Boolean" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["b"];
</script>

<script>
	let { a = true, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'a') a = value;
	}
</script>

<i>{id}</i><p>{'a=' + show(a)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
