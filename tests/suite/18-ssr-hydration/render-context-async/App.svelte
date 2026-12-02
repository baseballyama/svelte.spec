<script>
	import { getContext, setContext } from 'svelte';
	import Child from './Child.svelte';
	setContext('added', 'A');
	const x = await Promise.resolve(1);
</script>

<p>{getContext('given')} {x}</p>
<Child />
