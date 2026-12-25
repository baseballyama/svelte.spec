<svelte:options
	customElement={{
		shadow: { mode: 'open', delegatesFocus: true },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C {}; const K1 = class extends K0 { y = 9; attachShadow(init) { (this.__calls ??= []).push([3, init]); super.attachShadow(init); return (this.__other = document.createElement('div')); } static s = 'member 36'; }; const K2 = class extends K1 { y = 5; static s = 'member 37'; }; return K2; }
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c8');
	throw 'stop';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
