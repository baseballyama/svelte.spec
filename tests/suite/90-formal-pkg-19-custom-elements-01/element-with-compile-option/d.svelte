<svelte:options
	customElement={{
		tag: 'ce-f-p1901-element-with-compile-option-d'
	}}
/>

<script>
	let {  } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{[].join('|')}</p>
