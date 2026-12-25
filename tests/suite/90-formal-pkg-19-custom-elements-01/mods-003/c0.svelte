<svelte:options
	customElement={{
		shadow: 'none',
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { static s = 'member 31'; }; const K1 = class extends K0 { x = 0; n() { return 'member 32'; } static s = 'member 33'; }; const K2 = class extends K1 { y = 9; m() { return 'member 34'; } }; return K2; }
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c0');
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
