<svelte:options
	customElement={{
		shadow: 'open',
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { y = 1; n() { return 'member 31'; } }; const K1 = class extends K0 { y = 1; static s = 'member 32'; }; const K2 = class extends K1 { y = 1; attachShadow(init) { (this.__calls ??= []).push([5, init]); super.attachShadow(init); return null; } }; return K2; }
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c3');
	throw 'stop';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { q, p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['q=' + show(q), 'p=' + show(p)].join('|')}</p>
