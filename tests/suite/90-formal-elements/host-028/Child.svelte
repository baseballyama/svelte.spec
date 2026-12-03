<svelte:options customElement={{ tag: 'ce-f-el-028', props: { a: { attribute: "data-a", type: "Number" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["a","data-x"];
</script>

<script>
	let { extra = 3, ...rest } = $props();
	const id = ++count;
</script>

<i>{id}</i><p>{'extra=' + show(extra)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
