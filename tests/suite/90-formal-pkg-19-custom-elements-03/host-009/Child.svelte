<svelte:options customElement={{ tag: 'ce-f-p1903-host-009', props: { n: { type: "Array" }, list: { attribute: "data-list", reflect: true, type: "Object" }, fooBar: { type: "Number" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-list","data-x","foobar"];
</script>

<script>
	let { n = false, list = $bindable("x"), fooBar = $bindable(3), a = false, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'n') n = value;
		if (name === 'list') list = value;
		if (name === 'fooBar') fooBar = value;
		if (name === 'a') a = value;
	}
</script>

<i>{id}</i><p>{'n=' + show(n) + '|' + 'list=' + show(list) + '|' + 'fooBar=' + show(fooBar) + '|' + 'a=' + show(a)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
