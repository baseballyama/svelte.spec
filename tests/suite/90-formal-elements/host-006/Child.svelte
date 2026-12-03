<svelte:options customElement={{ tag: 'ce-f-el-006', props: { label: { attribute: "data-label" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x"];
</script>

<script>
	let { label = "x", ...rest } = $props();
	const id = ++count;
</script>

<i>{id}</i><p>{'label=' + show(label)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
