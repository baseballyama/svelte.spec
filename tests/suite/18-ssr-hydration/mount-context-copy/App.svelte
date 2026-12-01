<script>
	import { getContext, setContext } from 'svelte';
	import Child from './Child.svelte';
	setContext('added', 'by-root');
</script>

<p>{getContext('given')}</p>
<Child />
