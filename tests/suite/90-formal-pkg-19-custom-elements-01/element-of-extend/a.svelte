<svelte:options
	customElement={{
		tag: 'ce-f-p1901-element-of-extend-a',
		extend: (C) => { globalThis.__p1901_calls.push(C); const K0 = class extends C { x = 'a'; }; const K1 = class extends K0 { x = 'b'; m() { return 'member 14'; } }; const K2 = class extends K1 { m() { return 'member 15'; } }; return K2; }
	}}
/>

<script>
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
