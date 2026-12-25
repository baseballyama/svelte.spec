<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-017-d',
		shadow: { mode: closed, delegatesFocus: true }
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c8');
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
