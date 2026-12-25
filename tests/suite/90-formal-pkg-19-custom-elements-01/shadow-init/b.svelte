<svelte:options
	customElement={{
		tag: 'ce-f-p1901-shadow-init-b',
		shadow: { mode: 'open', delegatesFocus: true, slotAssignment: 'manual', clonable: false }
	}}
/>

<script>
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
