<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-024-a',
		shadow: { mode: own },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { n() { return 'member 38'; } attachShadow(init) { (this.__calls ??= []).push([5, init]); super.attachShadow(init); return null; } }; return K0; }
	}}
/>

<script module>
	export let own = 'open';
	console.log('c5');
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
