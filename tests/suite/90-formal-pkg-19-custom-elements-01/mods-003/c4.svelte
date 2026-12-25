<svelte:options
	customElement={{
		shadow: { mode: 'closed', delegatesFocus: false },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { static s = 'member 35'; }; const K1 = class extends K0 { y = 0; n() { return 'member 36'; } static s = 'member 37'; }; const K2 = class extends K1 { attachShadow(init) { (this.__calls ??= []).push([4, init]); return null; } }; return K2; }
	}}
/>

<script module>
	export let own = 'open';
	console.log('c4');
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
