<svelte:options
	customElement={{
		shadow: 'open',
		extend: mixin
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c5');
	own = 'open';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
