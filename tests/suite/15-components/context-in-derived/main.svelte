<script>
	import { setContext } from 'svelte';
	import Child from './Child.svelte';
	setContext('factor', 10);
</script>

<Child />
