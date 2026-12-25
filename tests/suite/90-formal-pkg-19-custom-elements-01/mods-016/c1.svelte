<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-016-a',
		shadow: { mode: own, delegatesFocus: false }
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c1');
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
