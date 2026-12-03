<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	let { s0, s1 } = $props();
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	setContext('a', 12);
	setContext('a', 1);
	console.log('C1.2 keys ' + [...getAllContexts().keys()].join(','));
</script>

{@render s1()}
{@render s0()}
