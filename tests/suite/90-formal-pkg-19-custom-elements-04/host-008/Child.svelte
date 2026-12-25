<svelte:options customElement={{ tag: 'ce-f-p1904-host-008', props: { fooBar: { attribute: "data-foobar", reflect: true, type: "Number" }, n: { reflect: true, type: "String" }, list: { attribute: "data-list", reflect: true, type: "Number" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-foobar","data-list"];
</script>

<script>
	export let fooBar = 7;
	export let n = false;
	export let list = "x";
	export let extra;
	const id = ++created;
	export function assign(name, value) {
		if (name === 'fooBar') fooBar = value;
		if (name === 'n') n = value;
		if (name === 'list') list = value;
		if (name === 'extra') extra = value;
	}
</script>

<i>{id}</i><p>{'fooBar=' + show(fooBar) + '|' + 'n=' + show(n) + '|' + 'list=' + show(list) + '|' + 'extra=' + show(extra)}</p><q>{keys.filter((k) => k in $$restProps).map((k) => k + '=' + show($$restProps[k])).join('|')}</q>
