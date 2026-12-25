<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-012-c',
		extend: (C) => { globalThis.__p1901_calls.push(C); return class extends HTMLElement {}; }
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c2');
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
