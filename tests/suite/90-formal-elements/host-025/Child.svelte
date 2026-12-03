<svelte:options customElement={{ tag: 'ce-f-el-025', props: { label: { attribute: "data-label", type: "Boolean" }, flag: { type: "String" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","label"];
</script>

<script>
	let { flag = true, a = true, ...rest } = $props();
	const id = ++count;
</script>

<i>{id}</i><p>{'flag=' + show(flag) + '|' + 'a=' + show(a)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
