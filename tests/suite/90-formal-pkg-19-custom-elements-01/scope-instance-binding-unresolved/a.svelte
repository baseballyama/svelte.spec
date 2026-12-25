<svelte:options
	customElement={{
		tag: 'ce-f-p1901-scope-instance-binding-unresolved-a',
		shadow: { mode: MODE }
	}}
/>

<script>
	let MODE = 'open';
	let {  } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{[].join('|')}</p>
