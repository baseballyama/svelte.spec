<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-003-a',
		shadow: { mode: own, delegatesFocus: false },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { y = 6; attachShadow(init) { (this.__calls ??= []).push([2, init]); return super.attachShadow({ ...init, mode: 'closed' }); } }; return K0; }
	}}
/>

<script module>
	export let own = 'open';
	console.log('c7');
	throw 'stop';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
