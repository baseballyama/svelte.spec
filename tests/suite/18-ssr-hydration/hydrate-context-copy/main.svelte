<script>
	import { hydrate, unmount, flushSync, getContext, setContext } from 'svelte';
	import Self from './main.svelte';
	import Child from './Child.svelte';
	setContext('added', 'by-root');
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<p>{getContext('given') ?? 'none'}</p>
<Child />
