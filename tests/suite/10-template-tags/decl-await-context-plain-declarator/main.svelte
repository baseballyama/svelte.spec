<script>
	import { setContext } from 'svelte';
	import Child from './Child.svelte';

	setContext('greeting', 'world');
</script>

<Child />
