<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-026-c',
		shadow: 'none',
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { y = 6; attachShadow(init) { (this.__calls ??= []).push([4, init]); return null; } }; const K1 = class extends K0 { x = 9; n() { return 'member 31'; } attachShadow(init) { (this.__calls ??= []).push([2, init]); return super.attachShadow({ ...init, mode: 'closed' }); } }; return K1; }
	}}
/>

<script module>
	export let own = 'open';
	console.log('c4');
	throw 'stop';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
