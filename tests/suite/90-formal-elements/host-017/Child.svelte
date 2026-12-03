<svelte:options customElement={{ tag: 'ce-f-el-017', props: { extra: { reflect: true, type: "Boolean" }, fooBar: { reflect: true, type: "Object" }, a: { attribute: "data-a", reflect: true } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","foobar"];
</script>

<script>
	let { extra = false, fooBar = "x", a = 3, label = 3, ...rest } = $props();
	const id = ++count;
</script>

<i>{id}</i><p>{'extra=' + show(extra) + '|' + 'fooBar=' + show(fooBar) + '|' + 'a=' + show(a) + '|' + 'label=' + show(label)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
