<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-009-c',
		shadow: { mode: own },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { x = 4; n() { return 'member 31'; } }; const K1 = class extends K0 { y = 2; }; const K2 = class extends K1 { y = 4; n() { return 'member 32'; } attachShadow(init) { (this.__calls ??= []).push([5, init]); super.attachShadow(init); return null; } static s = 'member 33'; }; return K2; }
	}}
/>

<script module>
	export let own = 'open';
	console.log('c0');
	own = 'open';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
