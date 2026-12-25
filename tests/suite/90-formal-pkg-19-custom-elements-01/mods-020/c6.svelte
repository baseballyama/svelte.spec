<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-020-b',
		shadow: { mode: 'closed', delegatesFocus: false }
	}}
/>

<script module>
	export let own = 'open';
	console.log('c6');
	own = 'closed';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
