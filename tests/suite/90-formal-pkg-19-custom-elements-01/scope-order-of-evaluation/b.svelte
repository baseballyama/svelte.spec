<svelte:options
	customElement={{
		tag: 'ce-f-p1901-scope-order-of-evaluation-b',
		shadow: { mode: missing },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log('never'); return C; }
	}}
/>

<script module>
	console.log('b');
	throw 'boom';
	console.log('not reached');
</script>

<script>
	let {  } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{[].join('|')}</p>
