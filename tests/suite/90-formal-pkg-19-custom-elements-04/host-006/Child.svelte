<svelte:options customElement={{ tag: 'ce-f-p1904-host-006', props: { list: { reflect: true, type: "Boolean" }, fooBar: { type: "Object" }, a: { reflect: true, type: "Number" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["foobar"];
</script>

<script>
	export let list;
	export let fooBar = true;
	export let a;
	export let flag;
	const id = ++created;
	export function assign(name, value) {
		if (name === 'list') list = value;
		if (name === 'fooBar') fooBar = value;
		if (name === 'a') a = value;
		if (name === 'flag') flag = value;
	}
</script>

<i>{id}</i><p>{'list=' + show(list) + '|' + 'fooBar=' + show(fooBar) + '|' + 'a=' + show(a) + '|' + 'flag=' + show(flag)}</p><q>{keys.filter((k) => k in $$restProps).map((k) => k + '=' + show($$restProps[k])).join('|')}</q>
