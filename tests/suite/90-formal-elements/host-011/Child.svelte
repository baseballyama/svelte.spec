<svelte:options customElement={{ tag: 'ce-f-el-011', props: { extra: { reflect: true, type: "String" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","extra"];
</script>

<script>
	let { a = 3, ...rest } = $props();
	const id = ++count;
</script>

<i>{id}</i><p>{'a=' + show(a)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
