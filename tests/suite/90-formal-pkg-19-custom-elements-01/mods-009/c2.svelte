<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-009-a',
		shadow: 'open',
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { n() { return 'member 34'; } attachShadow(init) { (this.__calls ??= []).push([1, init]); return super.attachShadow(init); } static s = 'member 35'; }; const K1 = class extends K0 { x = 3; attachShadow(init) { (this.__calls ??= []).push([2, init]); return super.attachShadow({ ...init, mode: 'closed' }); } static s = 'member 36'; }; const K2 = class extends K1 { attachShadow(init) { (this.__calls ??= []).push([2, init]); return super.attachShadow({ ...init, mode: 'closed' }); } }; return K2; }
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c2');
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { q, p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['q=' + show(q), 'p=' + show(p)].join('|')}</p>
