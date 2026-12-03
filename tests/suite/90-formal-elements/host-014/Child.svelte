<svelte:options customElement={{ tag: 'ce-f-el-014', props: { a: { attribute: "data-a", type: "String" }, extra: { attribute: "data-extra", reflect: true, type: "Boolean" }, label: { reflect: true, type: "String" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x"];
</script>

<script>
	let { a = false, extra, label = "x", n = 3, ...rest } = $props();
	const id = ++count;
</script>

<i>{id}</i><p>{'a=' + show(a) + '|' + 'extra=' + show(extra) + '|' + 'label=' + show(label) + '|' + 'n=' + show(n)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
