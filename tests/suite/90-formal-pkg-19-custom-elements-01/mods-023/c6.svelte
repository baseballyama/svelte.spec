<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-023-a',
		shadow: 'none',
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { x = 1; m() { return 'member 39'; } attachShadow(init) { (this.__calls ??= []).push([1, init]); return super.attachShadow(init); } static s = 'member 40'; }; const K1 = class extends K0 { x = 3; m() { return 'member 41'; } static s = 'member 42'; }; const K2 = class extends K1 { y = 4; n() { return 'member 43'; } }; return K2; }
	}}
/>

<script module>
	export let own = 'open';
	console.log('c6');
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
