<svelte:options
	customElement={{
		tag: 'ce-f-p1901-scope-order-of-evaluation-b',
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log('c'); throw 7; return C; }
	}}
/>

<script>
	let {  } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{[].join('|')}</p>
