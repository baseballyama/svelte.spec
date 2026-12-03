<svelte:options customElement={{ tag: 'ce-f-el-002', props: { a: { attribute: "data-a", reflect: true, type: "Object" }, n: { type: "Number" }, fooBar: {  } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","foobar"];
</script>

<script>
	let { a = false, n = false, fooBar = "x", flag = 3, ...rest } = $props();
	const id = ++count;
</script>

<i>{id}</i><p>{'a=' + show(a) + '|' + 'n=' + show(n) + '|' + 'fooBar=' + show(fooBar) + '|' + 'flag=' + show(flag)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
