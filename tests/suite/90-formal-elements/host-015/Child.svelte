<svelte:options customElement={{ tag: 'ce-f-el-015', props: { a: { type: "Object" }, extra: { type: "Number" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","extra"];
</script>

<script>
	let { a = "x", ...rest } = $props();
	const id = ++count;
</script>

<i>{id}</i><p>{'a=' + show(a)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
