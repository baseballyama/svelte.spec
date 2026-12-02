<script>
	import { mount, unmount, flushSync, tick } from 'svelte';
	import Child from './Child.svelte';
	export const api = { mount, unmount, flushSync, tick, Child };
</script>

<p>main</p>
