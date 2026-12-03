<svelte:options customElement={{ tag: 'ce-f-el-012', props: { extra: { type: "String" }, flag: { reflect: true, type: "Number" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x"];
</script>

<script>
	let { extra, flag = true, ...rest } = $props();
	const id = ++count;
</script>

<i>{id}</i><p>{'extra=' + show(extra) + '|' + 'flag=' + show(flag)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
