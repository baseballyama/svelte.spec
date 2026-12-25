<script>
	import Child from './Child.svelte';
	import { writable } from 'svelte/store';
	const store = writable('s');
</script>

<Child bind:$store={$store} />
