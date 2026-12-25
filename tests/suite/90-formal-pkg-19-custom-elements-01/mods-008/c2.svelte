<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-008-d',
		shadow: 'none',
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { x = 7; n() { return 'member 31'; } static s = 'member 32'; }; const K1 = class extends K0 { y = 9; n() { return 'member 33'; } attachShadow(init) { (this.__calls ??= []).push([2, init]); return super.attachShadow({ ...init, mode: 'closed' }); } static s = 'member 34'; }; const K2 = class extends K1 { n() { return 'member 35'; } }; return K2; }
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c2');
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
