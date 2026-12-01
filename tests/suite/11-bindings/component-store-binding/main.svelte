<script>
	import { writable } from 'svelte/store';
	import Child from './Child.svelte';
	const count = writable(1);
</script>

<Child bind:value={$count} />
<input type="number" bind:value={$count} />
<output>{$count}</output>
