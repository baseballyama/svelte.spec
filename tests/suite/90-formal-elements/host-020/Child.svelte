<svelte:options customElement={{ tag: 'ce-f-el-020', props: { label: { reflect: true, type: "Boolean" }, extra: { attribute: "data-extra", reflect: true, type: "String" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x"];
</script>

<script>
	let { label = "x", extra, n, ...rest } = $props();
	const id = ++count;
</script>

<i>{id}</i><p>{'label=' + show(label) + '|' + 'extra=' + show(extra) + '|' + 'n=' + show(n)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
