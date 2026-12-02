<script>
	import { getContext, getAllContexts } from 'svelte';
	const all = getAllContexts();
</script>

<span>{getContext('given')} {getContext('added')} {[...all.keys()].join(',')}</span>
