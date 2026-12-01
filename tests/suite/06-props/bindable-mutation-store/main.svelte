<script>
	import { writable } from 'svelte/store';
	import Child from './Child.svelte';

	const store = writable({ n: 0 });
	let raw = $state.raw({ n: 0 });
</script>

<Child bind:value={$store} />
<Child bind:value={raw} />
<p>{$store.n}</p>
<p>{raw.n}</p>
