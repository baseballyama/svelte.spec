<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	console.log('C2.0 keys ' + [...getAllContexts().keys()].join(','));
	console.log('C2.1 keys ' + [...getAllContexts().keys()].join(','));
	setContext('b', 7);
</script>


