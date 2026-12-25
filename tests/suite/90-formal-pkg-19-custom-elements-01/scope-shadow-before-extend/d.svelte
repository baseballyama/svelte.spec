<svelte:options
	customElement={{
		tag: 'ce-f-p1901-scope-shadow-before-extend-b'
	}}
/>

<script>
	let {  } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{[].join('|')}</p>
