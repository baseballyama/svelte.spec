<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-007-c',
		shadow: { mode: 'closed' },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { y = 8; n() { return 'member 34'; } static s = 'member 35'; }; const K1 = class extends K0 { y = 8; n() { return 'member 36'; } attachShadow(init) { (this.__calls ??= []).push([3, init]); super.attachShadow(init); return (this.__other = document.createElement('div')); } }; return K1; }
	}}
/>

<script module>
	export let own = 'open';
	console.log('c3');
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { q, p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['q=' + show(q), 'p=' + show(p)].join('|')}</p>
