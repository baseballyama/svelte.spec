<script>
	import { writable } from 'svelte/store';
	import Child from './Child.svelte';

	const store = writable({ n: 0 });
</script>

<Child bind:value={$store} />
<p>{$store.n}</p>
