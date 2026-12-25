<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-024-c',
		shadow: { mode: 'closed', delegatesFocus: true },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { m() { return 'member 34'; } }; const K1 = class extends K0 {}; const K2 = class extends K1 { m() { return 'member 35'; } }; return K2; }
	}}
/>

<script module>
	export let own = 'open';
	console.log('c3');
	own = 'open';
	throw 'stop';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { q, p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['q=' + show(q), 'p=' + show(p)].join('|')}</p>
