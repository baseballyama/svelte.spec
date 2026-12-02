<script>
	import { writable } from 'svelte/store';
	import Child from './Child.svelte';
	const state = writable(0);
</script>

<Child {state} />
<p>{$state}</p>
