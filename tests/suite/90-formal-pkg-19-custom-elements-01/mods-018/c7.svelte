<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-018-b',
		shadow: { mode: own },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { x = 1; attachShadow(init) { (this.__calls ??= []).push([3, init]); super.attachShadow(init); return (this.__other = document.createElement('div')); } }; const K1 = class extends K0 { y = 3; m() { return 'member 31'; } }; const K2 = class extends K1 { n() { return 'member 32'; } }; return K2; }
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c7');
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { q, p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['q=' + show(q), 'p=' + show(p)].join('|')}</p>
