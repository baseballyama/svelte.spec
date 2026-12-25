<svelte:options
	customElement={{
		tag: 'ce-f-p1901-scope-instance-binding-unresolved-a',
		extend: ext
	}}
/>

<script>
	let ext = 'x';
	let {  } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{[].join('|')}</p>
