<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	let { s0 } = $props();
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	setContext('a', 13);
	console.log('C2.1 had ' + hasContext('b'));
	setContext('a', 1);
	console.log('C2.3 keys ' + [...getAllContexts().keys()].join(','));
</script>

{@render s0()}
