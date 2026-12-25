<script>
	import { setContext } from 'svelte';
	import Child from './Child.svelte';

	setContext('key', 'value');
</script>

<Child />
