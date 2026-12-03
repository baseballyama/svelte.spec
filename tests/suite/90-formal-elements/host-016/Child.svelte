<svelte:options customElement={{ tag: 'ce-f-el-016', props: { label: { attribute: "data-label", type: "Boolean" }, n: { reflect: true }, fooBar: { reflect: true, type: "Boolean" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","fooBar","foobar","label"];
</script>

<script>
	let { n = 3, ...rest } = $props();
	const id = ++count;
</script>

<i>{id}</i><p>{'n=' + show(n)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
