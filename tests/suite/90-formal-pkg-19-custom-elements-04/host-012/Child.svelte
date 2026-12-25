<svelte:options customElement={{ tag: 'ce-f-p1904-host-012', props: { n: { attribute: "data-n", type: "Object" }, list: { reflect: true, type: "Object" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-n","foobar","list"];
</script>

<script>
	let { n = $bindable(), fooBar, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'n') n = value;
		if (name === 'fooBar') fooBar = value;
	}
</script>

<i>{id}</i><p>{'n=' + show(n) + '|' + 'fooBar=' + show(fooBar)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
