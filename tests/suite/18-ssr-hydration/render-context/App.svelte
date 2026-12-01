<script>
	import { getContext, hasContext, getAllContexts, setContext } from 'svelte';
	import Child from './Child.svelte';
	setContext('added', 'by-root');
</script>

<p>{getContext('a')} {hasContext('a')} {hasContext('missing')} {getAllContexts().get('b')}</p>
<Child />
