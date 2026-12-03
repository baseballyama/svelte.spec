<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	let { s0, s1 } = $props();
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	setContext('a', 11);
	console.log('C4.1 got ' + show(getContext('b')));
	setContext('a', 7);
	console.log('C4.3 keys ' + [...getAllContexts().keys()].join(','));
</script>

{@render s1()}
{@render s0()}
