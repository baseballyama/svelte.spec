<svelte:options customElement={{ tag: 'ce-f-p1903-host-012', props: { n: { reflect: true, type: "Array" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","n"];
</script>

<script>
	let { a = false, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'a') a = value;
	}
</script>

<i>{id}</i><p>{'a=' + show(a)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
