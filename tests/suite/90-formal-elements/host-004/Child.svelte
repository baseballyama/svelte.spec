<svelte:options customElement={{ tag: 'ce-f-el-004', props: { extra: { attribute: "data-extra", reflect: true, type: "Number" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x"];
</script>

<script>
	let { extra = "x", ...rest } = $props();
	const id = ++count;
</script>

<i>{id}</i><p>{'extra=' + show(extra)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
