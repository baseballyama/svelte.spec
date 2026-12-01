<script>
	import { getContext, setContext, hasContext } from 'svelte';
	setContext('added', 'by child');
</script>

<p>{getContext('given')} {hasContext('added')}</p>
