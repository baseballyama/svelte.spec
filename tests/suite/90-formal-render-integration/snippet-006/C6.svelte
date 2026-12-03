<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	let { s0 } = $props();
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	console.log('C6.0 keys ' + [...getAllContexts().keys()].join(','));
</script>

{@render s0()}
