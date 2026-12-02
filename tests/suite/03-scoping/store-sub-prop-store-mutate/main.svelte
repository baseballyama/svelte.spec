<script>
	import { writable } from 'svelte/store';
	import Child from './Child.svelte';
	const attrs = writable({ count: 0 });
</script>

<Child {attrs} />
<p>{$attrs.count}</p>
