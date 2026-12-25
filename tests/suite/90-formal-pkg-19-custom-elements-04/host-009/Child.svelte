<svelte:options customElement={{ tag: 'ce-f-p1904-host-009', props: { fooBar: { reflect: true, type: "Number" }, flag: {}, n: { reflect: true, type: "Boolean" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = [];
</script>

<script>
	let { fooBar = false, flag, n = 7, a = true, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'fooBar') fooBar = value;
		if (name === 'flag') flag = value;
		if (name === 'n') n = value;
		if (name === 'a') a = value;
	}
</script>

<i>{id}</i><p>{'fooBar=' + show(fooBar) + '|' + 'flag=' + show(flag) + '|' + 'n=' + show(n) + '|' + 'a=' + show(a)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
