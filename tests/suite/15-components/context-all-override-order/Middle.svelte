<script>
	import { setContext } from 'svelte';
	import Child from './Child.svelte';
	setContext('b', 'middle');
	setContext('a', 'middle');
</script>

<Child />
