<svelte:options
	customElement={{
		shadow: { mode: 'open' },
		extend: mixin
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
