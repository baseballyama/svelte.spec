<svelte:options customElement={{ tag: 'ce-f-p1904-host-002', props: { list: { attribute: "data-list", reflect: true, type: "Object" }, flag: { attribute: "data-flag" }, a: { reflect: true, type: "String" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["a","data-flag","foobar"];
</script>

<script>
	export let list;
	export let flag = true;
	export let fooBar = "x";
	const id = ++created;
	export function assign(name, value) {
		if (name === 'list') list = value;
		if (name === 'flag') flag = value;
		if (name === 'fooBar') fooBar = value;
	}
</script>

<i>{id}</i><p>{'list=' + show(list) + '|' + 'flag=' + show(flag) + '|' + 'fooBar=' + show(fooBar)}</p><q>{keys.filter((k) => k in $$restProps).map((k) => k + '=' + show($$restProps[k])).join('|')}</q>
