<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-015-a',
		shadow: { mode: closed },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { attachShadow(init) { (this.__calls ??= []).push([3, init]); super.attachShadow(init); return (this.__other = document.createElement('div')); } static s = 'member 34'; }; const K1 = class extends K0 { x = 3; attachShadow(init) { (this.__calls ??= []).push([6, init]); return (this.__other = document.createElement('div')); } }; return K1; }
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c3');
	own = 'open';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
