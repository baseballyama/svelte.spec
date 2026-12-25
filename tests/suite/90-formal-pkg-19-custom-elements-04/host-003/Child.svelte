<svelte:options customElement={{ tag: 'ce-f-p1904-host-003', props: { extra: { type: "Number" }, fooBar: { reflect: true }, a: { attribute: "data-a", reflect: true, type: "Number" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-a","foobar"];
</script>

<script>
	export let extra = true;
	export let fooBar = true;
	export let a = 7;
	export let list;
	const id = ++created;
	export function assign(name, value) {
		if (name === 'extra') extra = value;
		if (name === 'fooBar') fooBar = value;
		if (name === 'a') a = value;
		if (name === 'list') list = value;
	}
</script>

<i>{id}</i><p>{'extra=' + show(extra) + '|' + 'fooBar=' + show(fooBar) + '|' + 'a=' + show(a) + '|' + 'list=' + show(list)}</p><q>{keys.filter((k) => k in $$restProps).map((k) => k + '=' + show($$restProps[k])).join('|')}</q>
