<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-017-a',
		shadow: { mode: 'open', delegatesFocus: false },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { x = 1; m() { return 'member 31'; } static s = 'member 32'; }; return K0; }
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c2');
	throw 'stop';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
