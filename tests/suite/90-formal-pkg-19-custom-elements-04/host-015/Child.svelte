<svelte:options customElement={{ tag: 'ce-f-p1904-host-015', props: { flag: { reflect: true, type: "Number" }, extra: { attribute: "data-extra", reflect: true, type: "Number" }, list: { type: "String" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = [];
</script>

<script>
	export let flag = "x";
	export let extra;
	export let list = 7;
	export let a;
	const id = ++created;
	export function assign(name, value) {
		if (name === 'flag') flag = value;
		if (name === 'extra') extra = value;
		if (name === 'list') list = value;
		if (name === 'a') a = value;
	}
</script>

<i>{id}</i><p>{'flag=' + show(flag) + '|' + 'extra=' + show(extra) + '|' + 'list=' + show(list) + '|' + 'a=' + show(a)}</p><q>{keys.filter((k) => k in $$restProps).map((k) => k + '=' + show($$restProps[k])).join('|')}</q>
