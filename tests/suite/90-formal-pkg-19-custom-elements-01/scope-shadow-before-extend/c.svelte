<svelte:options
	customElement={{
		tag: 'ce-f-p1901-scope-shadow-before-extend-a',
		shadow: { mode: 'open' },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log('c'); const K0 = class extends C {}; return K0; }
	}}
/>

<script>
	let {  } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{[].join('|')}</p>
