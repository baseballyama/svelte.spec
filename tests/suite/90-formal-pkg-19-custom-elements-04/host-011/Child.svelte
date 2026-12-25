<svelte:options customElement={{ tag: 'ce-f-p1904-host-011', props: { fooBar: { attribute: "data-foobar", reflect: true }, extra: { reflect: true, type: "Array" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["extra"];
</script>

<script>
	let { fooBar = 7, flag = true, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'fooBar') fooBar = value;
		if (name === 'flag') flag = value;
	}
</script>

<i>{id}</i><p>{'fooBar=' + show(fooBar) + '|' + 'flag=' + show(flag)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
