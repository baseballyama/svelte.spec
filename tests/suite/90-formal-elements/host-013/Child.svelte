<svelte:options customElement={{ tag: 'ce-f-el-013', props: { label: {  }, extra: { attribute: "data-extra", reflect: true, type: "Boolean" }, flag: { reflect: true, type: "Number" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","extra","flag","foobar"];
</script>

<script>
	let { label = true, fooBar = false, ...rest } = $props();
	const id = ++count;
</script>

<i>{id}</i><p>{'label=' + show(label) + '|' + 'fooBar=' + show(fooBar)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
