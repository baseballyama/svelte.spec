<svelte:options customElement={{ tag: 'ce-f-el-010', props: { flag: {  } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x"];
</script>

<script>
	let { flag = true, ...rest } = $props();
	const id = ++count;
</script>

<i>{id}</i><p>{'flag=' + show(flag)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
