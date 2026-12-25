<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-018-b',
		shadow: 'open',
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { x = 4; attachShadow(init) { (this.__calls ??= []).push([6, init]); return (this.__other = document.createElement('div')); } }; return K0; }
	}}
/>

<script module>
	export let own = 'open';
	console.log('c8');
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
