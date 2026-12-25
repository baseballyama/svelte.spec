<svelte:options
	customElement={{
		tag: 'ce-f-p1901-define-twice-a',
		shadow: 'none'
	}}
/>

<script>
	let {  } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{[].join('|')}</p>
