<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-029-c',
		shadow: 'none',
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { n() { return 'member 31'; } }; const K1 = class extends K0 { x = 9; n() { return 'member 32'; } static s = 'member 33'; }; const K2 = class extends K1 { x = 1; }; return K2; }
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c3');
	own = 'closed';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
