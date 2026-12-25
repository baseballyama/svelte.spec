<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-015-d',
		shadow: 'none',
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { x = 0; attachShadow(init) { (this.__calls ??= []).push([2, init]); return super.attachShadow({ ...init, mode: 'closed' }); } }; const K1 = class extends K0 {}; return K1; }
	}}
/>

<script module>
	export let own = 'open';
	console.log('c6');
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { q, p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['q=' + show(q), 'p=' + show(p)].join('|')}</p>
