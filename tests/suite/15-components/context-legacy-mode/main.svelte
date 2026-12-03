<script>
	import { setContext } from 'svelte';
	import Child from './Child.svelte';
	export let value = 'legacy';
	setContext('k', value);
</script>

<Child />
