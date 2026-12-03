<svelte:options customElement={{ tag: 'ce-f-el-024', props: { flag: { reflect: true, type: "String" }, extra: { attribute: "data-extra", reflect: true, type: "Object" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x"];
</script>

<script>
	let { flag = "x", extra = true, a = false, ...rest } = $props();
	const id = ++count;
</script>

<i>{id}</i><p>{'flag=' + show(flag) + '|' + 'extra=' + show(extra) + '|' + 'a=' + show(a)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
