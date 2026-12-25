<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-010-c',
		shadow: 'open',
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { y = 1; n() { return 'member 31'; } attachShadow(init) { (this.__calls ??= []).push([1, init]); return super.attachShadow(init); } }; return K0; }
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c1');
	own = 'open';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
