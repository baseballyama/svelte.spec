<svelte:options customElement={{ tag: 'ce-f-p1904-host-000', props: { list: { reflect: true, type: "Array" }, flag: {} } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = [];
</script>

<script>
	let { list = 7, flag = "x", n = true, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'list') list = value;
		if (name === 'flag') flag = value;
		if (name === 'n') n = value;
	}
</script>

<i>{id}</i><p>{'list=' + show(list) + '|' + 'flag=' + show(flag) + '|' + 'n=' + show(n)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
