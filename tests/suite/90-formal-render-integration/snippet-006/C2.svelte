<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	let { s0 } = $props();
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	setContext('a', 14);
	console.log('C2.1 keys ' + [...getAllContexts().keys()].join(','));
</script>

{@render s0()}
