<script>
	import { setContext } from 'svelte';
	import Child from './Child.svelte';
	setContext('k', 'v');
</script>

<Child />
