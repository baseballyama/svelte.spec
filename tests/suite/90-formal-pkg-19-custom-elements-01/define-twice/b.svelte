<svelte:options
	customElement={{
		tag: 'ce-f-p1901-define-twice-a',
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log('b'); const K0 = class extends C {}; return K0; }
	}}
/>

<script>
	let {  } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{[].join('|')}</p>
