<svelte:options customRenderer="./renderer.js" />
<script>
	import { getContext, setContext } from 'svelte';
	import Child from './Child.svelte';
	const message = getContext('message');
	setContext('extra', 'set by scene');
</script>
<box>{message}</box>
<Child />
