<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-028-b',
		shadow: { mode: local2 }
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c2');
	own = 'open';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
