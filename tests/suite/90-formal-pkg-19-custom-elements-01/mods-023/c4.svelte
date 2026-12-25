<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-023-a',
		shadow: { mode: own, delegatesFocus: false }
	}}
/>

<script module>
	export let own = 'open';
	console.log('c4');
	own = 'open';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
