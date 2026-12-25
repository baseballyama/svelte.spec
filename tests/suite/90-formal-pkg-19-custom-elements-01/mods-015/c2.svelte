<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-015-a',
		shadow: { mode: own, delegatesFocus: true },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { x = 2; m() { return 'member 31'; } attachShadow(init) { (this.__calls ??= []).push([5, init]); super.attachShadow(init); return null; } }; const K1 = class extends K0 { m() { return 'member 32'; } static s = 'member 33'; }; return K1; }
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c2');
	own = 'closed';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
