<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-007-c',
		shadow: { mode: 'closed' },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { attachShadow(init) { (this.__calls ??= []).push([2, init]); return super.attachShadow({ ...init, mode: 'closed' }); } static s = 'member 33'; }; return K0; }
	}}
/>

<script module>
	export let own = 'open';
	console.log('c2');
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
