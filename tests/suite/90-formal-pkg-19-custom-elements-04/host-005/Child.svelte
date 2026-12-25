<svelte:options customElement={{ tag: 'ce-f-p1904-host-005', props: { a: { reflect: true, type: "String" }, fooBar: { reflect: true, type: "String" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["foobar"];
</script>

<script>
	let { a = true, fooBar = 7, list = true, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'a') a = value;
		if (name === 'fooBar') fooBar = value;
		if (name === 'list') list = value;
	}
</script>

<i>{id}</i><p>{'a=' + show(a) + '|' + 'fooBar=' + show(fooBar) + '|' + 'list=' + show(list)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
