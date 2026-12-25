<svelte:options
	customElement={{
		tag: 'ce-f-p1901-define-twice-c'
	}}
/>

<script>
	let {  } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{[].join('|')}</p>
