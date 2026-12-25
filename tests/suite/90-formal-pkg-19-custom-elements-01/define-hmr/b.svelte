<svelte:options
	customElement={{
		tag: 'ce-f-p1901-define-hmr-b',
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log('b'); const K0 = class extends C { x = 1; }; return K0; }
	}}
/>

<script>
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
