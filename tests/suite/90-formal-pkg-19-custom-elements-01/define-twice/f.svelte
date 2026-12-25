<svelte:options
	customElement={{
		tag: 'ce-f-p1901-define-twice-u'
	}}
/>

<script>
	let {  } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{[].join('|')}</p>
