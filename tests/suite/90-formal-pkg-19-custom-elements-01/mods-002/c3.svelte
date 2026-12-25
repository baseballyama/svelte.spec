<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-002-a',
		shadow: { mode: closed },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { m() { return 'member 31'; } static s = 'member 32'; }; const K1 = class extends K0 { y = 2; n() { return 'member 33'; } static s = 'member 34'; }; const K2 = class extends K1 { n() { return 'member 35'; } attachShadow(init) { (this.__calls ??= []).push([5, init]); super.attachShadow(init); return null; } }; return K2; }
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c3');
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
