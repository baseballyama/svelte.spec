<svelte:options
	customElement={{
		tag: 'ce-f-p1901-define-twice-h'
	}}
/>

<script>
	let {  } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{[].join('|')}</p>
