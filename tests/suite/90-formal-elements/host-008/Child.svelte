<svelte:options customElement={{ tag: 'ce-f-el-008', props: { flag: { type: "String" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","flag"];
</script>

<script>
	let { n = true, ...rest } = $props();
	const id = ++count;
</script>

<i>{id}</i><p>{'n=' + show(n)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
