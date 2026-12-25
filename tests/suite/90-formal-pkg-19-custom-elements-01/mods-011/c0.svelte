<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-011-c',
		extend: local
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c0');
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { q, p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['q=' + show(q), 'p=' + show(p)].join('|')}</p>
