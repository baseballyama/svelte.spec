<script>
	import { setContext } from 'svelte';
	import Child from './Child.svelte';
	setContext('a', 1);
	setContext('b', undefined);
</script>

<Child />
