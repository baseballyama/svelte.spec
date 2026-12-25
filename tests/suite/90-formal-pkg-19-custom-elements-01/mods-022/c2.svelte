<svelte:options
	customElement={{
		shadow: { mode: own, delegatesFocus: false }
	}}
/>

<script module>
	export let own = 'open';
	console.log('c2');
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
