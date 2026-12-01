<script>
	import { writable } from 'svelte/store';
	import Child from './Child.svelte';
	const store = writable('from prop');
</script>

<Child state={store} />
<button onclick={() => store.set('changed')}>x</button>
