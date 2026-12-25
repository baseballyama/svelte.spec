<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-026-b',
		shadow: { mode: 'open' }
	}}
/>

<script module>
	export let own = 'open';
	console.log('c2');
	own = 'closed';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
