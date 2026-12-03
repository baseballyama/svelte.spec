<svelte:options customElement={{ tag: 'ce-f-el-021', props: { flag: { reflect: true, type: "Boolean" }, n: { type: "Boolean" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x"];
</script>

<script>
	let { flag = "x", n = "x", ...rest } = $props();
	const id = ++count;
</script>

<i>{id}</i><p>{'flag=' + show(flag) + '|' + 'n=' + show(n)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
