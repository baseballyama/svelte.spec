<svelte:options customElement={{ tag: 'ce-f-p1904-host-013', props: { list: { reflect: true }, a: { reflect: true, type: "String" }, fooBar: { attribute: "data-foobar" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-foobar","list"];
</script>

<script>
	export let a = true;
	export let fooBar = false;
	export let n = false;
	const id = ++created;
	export function assign(name, value) {
		if (name === 'a') a = value;
		if (name === 'fooBar') fooBar = value;
		if (name === 'n') n = value;
	}
</script>

<i>{id}</i><p>{'a=' + show(a) + '|' + 'fooBar=' + show(fooBar) + '|' + 'n=' + show(n)}</p><q>{keys.filter((k) => k in $$restProps).map((k) => k + '=' + show($$restProps[k])).join('|')}</q>
