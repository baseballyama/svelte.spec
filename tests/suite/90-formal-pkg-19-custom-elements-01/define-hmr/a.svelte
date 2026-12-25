<svelte:options
	customElement={{
		tag: 'ce-f-p1901-define-hmr-u',
		shadow: { mode: missing },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log('never'); return C; }
	}}
/>

<script module>
	console.log('a');
</script>

<script>
	let {  } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{[].join('|')}</p>
