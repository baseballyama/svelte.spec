<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-003-c',
		shadow: 'open',
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { m() { return 'member 38'; } attachShadow(init) { (this.__calls ??= []).push([3, init]); super.attachShadow(init); return (this.__other = document.createElement('div')); } }; const K1 = class extends K0 { x = 3; n() { return 'member 39'; } attachShadow(init) { (this.__calls ??= []).push([6, init]); return (this.__other = document.createElement('div')); } static s = 'member 40'; }; return K1; }
	}}
/>

<script module>
	export let own = 'open';
	console.log('c6');
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { q, p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['q=' + show(q), 'p=' + show(p)].join('|')}</p>
