<svelte:options
	customElement={{
		tag: 'ce-f-p1901-shadow-init-c',
		shadow: { serializable: true, mode: m }
	}}
/>

<script module>
	export let m = 'closed';
</script>

<script>
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
