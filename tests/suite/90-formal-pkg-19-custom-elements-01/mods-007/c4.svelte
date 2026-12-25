<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-007-a',
		shadow: 'open',
		extend: mixin
	}}
/>

<script module>
	export let own = 'open';
	console.log('c4');
	own = 'closed';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { q, p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['q=' + show(q), 'p=' + show(p)].join('|')}</p>
