<svelte:options
	customElement={{
		shadow: 'open',
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { m() { return 'member 32'; } static s = 'member 33'; }; const K1 = class extends K0 { m() { return 'member 34'; } static s = 'member 35'; }; return K1; }
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c7');
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
