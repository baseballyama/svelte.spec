<svelte:options customElement={{ tag: 'ce-f-el-005', props: { label: { type: "Number" }, flag: { type: "String" }, extra: { attribute: "data-extra", reflect: true, type: "Boolean" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","label"];
</script>

<script>
	let { flag = "x", extra = true, n = "x", ...rest } = $props();
	const id = ++count;
</script>

<i>{id}</i><p>{'flag=' + show(flag) + '|' + 'extra=' + show(extra) + '|' + 'n=' + show(n)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
