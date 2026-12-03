<svelte:options customElement={{ tag: 'ce-f-el-018', props: { fooBar: { attribute: "data-foobar", reflect: true, type: "Number" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","foobar"];
</script>

<script>
	let { fooBar = true, n, ...rest } = $props();
	const id = ++count;
</script>

<i>{id}</i><p>{'fooBar=' + show(fooBar) + '|' + 'n=' + show(n)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
