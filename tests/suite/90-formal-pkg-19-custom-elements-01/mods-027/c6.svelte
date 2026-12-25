<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-027-d',
		shadow: { mode: 'open' },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { x = 8; }; const K1 = class extends K0 {}; const K2 = class extends K1 { x = 7; n() { return 'member 31'; } attachShadow(init) { (this.__calls ??= []).push([4, init]); return null; } }; return K2; }
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c6');
	own = 'open';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
