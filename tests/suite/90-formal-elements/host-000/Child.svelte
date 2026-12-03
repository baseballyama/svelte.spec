<svelte:options customElement={{ tag: 'ce-f-el-000', props: { label: { type: "Number" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","label"];
</script>

<script>
	let { n = 3, ...rest } = $props();
	const id = ++count;
</script>

<i>{id}</i><p>{'n=' + show(n)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
