<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-000-d',
		shadow: { mode: own },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { y = 9; m() { return 'member 31'; } }; const K1 = class extends K0 { m() { return 'member 32'; } }; const K2 = class extends K1 { y = 8; static s = 'member 33'; }; return K2; }
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c1');
	own = 'open';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
