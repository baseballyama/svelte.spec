<svelte:options
	customElement={{
		tag: 'ce-f-p1901-element-with-and-without-tag-a'
	}}
/>

<script>
	let {  } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{[].join('|')}</p>
