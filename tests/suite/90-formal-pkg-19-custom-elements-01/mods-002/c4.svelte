<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-002-c',
		shadow: 'none',
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { y = 5; n() { return 'member 36'; } attachShadow(init) { (this.__calls ??= []).push([1, init]); return super.attachShadow(init); } }; return K0; }
	}}
/>

<script module>
	export let own = 'open';
	console.log('c4');
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
