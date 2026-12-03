<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	console.log('C1.0 keys ' + [...getAllContexts().keys()].join(','));
	setContext('a', 1);
	console.log('C1.2 got ' + show(getContext('a')));
</script>


