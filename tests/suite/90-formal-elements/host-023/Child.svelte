<svelte:options customElement={{ tag: 'ce-f-el-023', props: { a: { reflect: true, type: "Boolean" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x"];
</script>

<script>
	let { a = "x", ...rest } = $props();
	const id = ++count;
</script>

<i>{id}</i><p>{'a=' + show(a)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
