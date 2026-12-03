<svelte:options customElement={{ tag: 'ce-f-el-019', props: { a: { type: "String" }, n: { type: "Number" }, fooBar: { type: "Object" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["a","data-x","foobar"];
</script>

<script>
	let { n = false, fooBar = "x", label = 3, ...rest } = $props();
	const id = ++count;
</script>

<i>{id}</i><p>{'n=' + show(n) + '|' + 'fooBar=' + show(fooBar) + '|' + 'label=' + show(label)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
