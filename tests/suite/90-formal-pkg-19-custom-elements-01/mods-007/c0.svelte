<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-007-b',
		shadow: 'none',
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { n() { return 'member 31'; } attachShadow(init) { (this.__calls ??= []).push([4, init]); return null; } }; const K1 = class extends K0 { x = 6; n() { return 'member 32'; } }; return K1; }
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c0');
	own = 'closed';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
