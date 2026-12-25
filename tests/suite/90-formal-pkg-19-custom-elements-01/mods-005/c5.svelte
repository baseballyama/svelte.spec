<svelte:options
	customElement={{
		shadow: { mode: closed },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { y = 0; static s = 'member 31'; }; const K1 = class extends K0 { x = 9; }; return K1; }
	}}
/>

<script module>
	export let own = 'open';
	console.log('c5');
	own = 'open';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
