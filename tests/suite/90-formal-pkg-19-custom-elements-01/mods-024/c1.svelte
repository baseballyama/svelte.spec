<svelte:options
	customElement={{
		shadow: { mode: local2 },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { m() { return 'member 31'; } }; const K1 = class extends K0 { x = 5; n() { return 'member 32'; } static s = 'member 33'; }; return K1; }
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c1');
	throw 'stop';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
