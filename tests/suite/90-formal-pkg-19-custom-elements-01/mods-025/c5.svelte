<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-025-d',
		shadow: { mode: own, delegatesFocus: false },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { x = 7; n() { return 'member 31'; } }; const K1 = class extends K0 { attachShadow(init) { (this.__calls ??= []).push([6, init]); return (this.__other = document.createElement('div')); } static s = 'member 32'; }; return K1; }
	}}
/>

<script module>
	export let own = 'open';
	console.log('c5');
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
