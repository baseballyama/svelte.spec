<svelte:options
	customElement={{
		tag: 'ce-f-p1901-define-twice-a'
	}}
/>

<script>
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
