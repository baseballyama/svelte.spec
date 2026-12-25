<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-017-a',
		shadow: { mode: 'closed', delegatesFocus: false }
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c6');
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
