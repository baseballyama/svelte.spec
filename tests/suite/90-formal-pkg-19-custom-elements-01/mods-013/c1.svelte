<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-013-b',
		shadow: { mode: own, delegatesFocus: false },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { x = 1; m() { return 'member 31'; } attachShadow(init) { (this.__calls ??= []).push([3, init]); super.attachShadow(init); return (this.__other = document.createElement('div')); } }; const K1 = class extends K0 { x = 7; m() { return 'member 32'; } attachShadow(init) { (this.__calls ??= []).push([5, init]); super.attachShadow(init); return null; } }; return K1; }
	}}
/>

<script module>
	export let own = 'open';
	console.log('c1');
	own = 'open';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
