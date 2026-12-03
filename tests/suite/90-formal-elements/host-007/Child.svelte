<svelte:options customElement={{ tag: 'ce-f-el-007', props: { fooBar: { attribute: "data-foobar", reflect: true, type: "Boolean" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","foobar"];
</script>

<script>
	let { fooBar = true, ...rest } = $props();
	const id = ++count;
</script>

<i>{id}</i><p>{'fooBar=' + show(fooBar)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
