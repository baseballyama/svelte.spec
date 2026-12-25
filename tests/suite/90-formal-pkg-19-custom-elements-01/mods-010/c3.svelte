<svelte:options
	customElement={{
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C {}; const K1 = class extends K0 { m() { return 'member 32'; } }; const K2 = class extends K1 { n() { return 'member 33'; } attachShadow(init) { (this.__calls ??= []).push([1, init]); return super.attachShadow(init); } }; return K2; }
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
