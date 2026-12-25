<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-001-b',
		shadow: 'none',
		extend: (C) => { globalThis.__p1901_calls.push(C); return class extends HTMLElement {}; }
	}}
/>

<script module>
	export let own = 'open';
	console.log('c0');
	own = 'open';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
