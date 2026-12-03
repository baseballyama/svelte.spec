<svelte:options customElement={{ tag: 'ce-f-el-022', props: { a: {  }, flag: { type: "Object" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x"];
</script>

<script>
	let { a = true, flag = false, extra, ...rest } = $props();
	const id = ++count;
</script>

<i>{id}</i><p>{'a=' + show(a) + '|' + 'flag=' + show(flag) + '|' + 'extra=' + show(extra)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
