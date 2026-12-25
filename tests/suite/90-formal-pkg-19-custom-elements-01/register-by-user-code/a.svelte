<svelte:options
	customElement={{
		props: { p: {} }
	}}
/>

<script>
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
