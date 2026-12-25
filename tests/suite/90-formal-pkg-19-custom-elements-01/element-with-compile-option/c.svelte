<svelte:options
	customElement={{
		extend: (C) => { globalThis.__p1901_calls.push(C); const K0 = class extends C { x = 1; }; const K1 = class extends K0 { x = 2; y() { return 'member 13'; } }; return K1; }
	}}
/>

<script>
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
