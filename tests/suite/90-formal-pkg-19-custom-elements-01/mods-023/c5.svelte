<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-023-c',
		shadow: { mode: 'closed', delegatesFocus: true },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { y = 2; n() { return 'member 34'; } static s = 'member 35'; }; const K1 = class extends K0 { x = 0; n() { return 'member 36'; } static s = 'member 37'; }; const K2 = class extends K1 { y = 2; static s = 'member 38'; }; return K2; }
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c5');
	own = 'closed';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { q, p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['q=' + show(q), 'p=' + show(p)].join('|')}</p>
