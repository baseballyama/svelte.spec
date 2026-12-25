<svelte:options
	customElement={{
		shadow: { mode: 'open', delegatesFocus: false }
	}}
/>

<script module>
	export let own = 'open';
	console.log('c2');
	own = 'open';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { q, p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['q=' + show(q), 'p=' + show(p)].join('|')}</p>
