<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-016-c',
		shadow: { mode: local2 },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { x = 4; m() { return 'member 31'; } attachShadow(init) { (this.__calls ??= []).push([5, init]); super.attachShadow(init); return null; } static s = 'member 32'; }; const K1 = class extends K0 { m() { return 'member 33'; } }; const K2 = class extends K1 { m() { return 'member 34'; } attachShadow(init) { (this.__calls ??= []).push([4, init]); return null; } }; return K2; }
	}}
/>

<script module>
	export let own = 'open';
	console.log('c7');
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
