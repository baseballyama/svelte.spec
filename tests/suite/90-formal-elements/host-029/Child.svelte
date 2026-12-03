<svelte:options customElement={{ tag: 'ce-f-el-029', props: { fooBar: { attribute: "data-foobar", type: "Number" }, extra: { reflect: true, type: "Boolean" }, n: { reflect: true, type: "String" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","foobar"];
</script>

<script>
	let { fooBar = 3, extra = "x", n = false, a = true, ...rest } = $props();
	const id = ++count;
</script>

<i>{id}</i><p>{'fooBar=' + show(fooBar) + '|' + 'extra=' + show(extra) + '|' + 'n=' + show(n) + '|' + 'a=' + show(a)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
