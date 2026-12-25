<svelte:options customElement={{ tag: 'ce-f-p1904-host-014', props: { a: { attribute: "data-a", type: "Number" }, list: { attribute: "data-list", reflect: true, type: "Array" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["a","data-a","data-list"];
</script>

<script>
	let { list = $bindable(), n = false, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'list') list = value;
		if (name === 'n') n = value;
	}
</script>

<i>{id}</i><p>{'list=' + show(list) + '|' + 'n=' + show(n)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
