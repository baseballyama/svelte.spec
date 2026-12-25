<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-006-d',
		shadow: { mode: closed },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { y = 9; m() { return 'member 33'; } static s = 'member 34'; }; const K1 = class extends K0 { y = 2; n() { return 'member 35'; } static s = 'member 36'; }; const K2 = class extends K1 { y = 9; attachShadow(init) { (this.__calls ??= []).push([4, init]); return null; } }; return K2; }
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c8');
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
