<svelte:options customElement={{ tag: 'ce-f-el-009', props: { fooBar: { reflect: true, type: "Boolean" }, flag: { type: "Object" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","foobar"];
</script>

<script>
	let { fooBar = true, flag = "x", n = false, ...rest } = $props();
	const id = ++count;
</script>

<i>{id}</i><p>{'fooBar=' + show(fooBar) + '|' + 'flag=' + show(flag) + '|' + 'n=' + show(n)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
