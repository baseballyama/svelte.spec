<svelte:options customElement={{ tag: 'ce-f-p1904-host-001', props: { n: { attribute: "data-n" }, flag: { attribute: "data-flag", reflect: true, type: "Number" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-flag","data-n","n"];
</script>

<script>
	export let flag = "x";
	export let list;
	const id = ++created;
	export function assign(name, value) {
		if (name === 'flag') flag = value;
		if (name === 'list') list = value;
	}
</script>

<i>{id}</i><p>{'flag=' + show(flag) + '|' + 'list=' + show(list)}</p><q>{keys.filter((k) => k in $$restProps).map((k) => k + '=' + show($$restProps[k])).join('|')}</q>
