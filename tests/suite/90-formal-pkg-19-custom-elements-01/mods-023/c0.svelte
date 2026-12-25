<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-023-c',
		shadow: { mode: own },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { x = 8; attachShadow(init) { (this.__calls ??= []).push([3, init]); super.attachShadow(init); return (this.__other = document.createElement('div')); } static s = 'member 31'; }; const K1 = class extends K0 { x = 8; n() { return 'member 32'; } }; const K2 = class extends K1 { m() { return 'member 33'; } attachShadow(init) { (this.__calls ??= []).push([3, init]); super.attachShadow(init); return (this.__other = document.createElement('div')); } }; return K2; }
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c0');
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
