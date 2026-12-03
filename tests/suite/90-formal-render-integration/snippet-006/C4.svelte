<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	let { s0 } = $props();
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	setContext('a', 18);
	console.log('C4.1 keys ' + [...getAllContexts().keys()].join(','));
	console.log('C4.2 got ' + show(getContext('b')));
	console.log('C4.3 had ' + hasContext('a'));
</script>

{@render s0()}
