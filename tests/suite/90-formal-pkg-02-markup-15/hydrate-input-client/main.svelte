<script module>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Child from './Child.svelte';
	import Self from './main.svelte';
	const run = { source: '' };
</script>

<script>
	let { values = { v: "server", c: true, o: { value: "server" } } } = $props();
	// the server output, before hydration changes it
	if (typeof document !== 'undefined') run.source ||= document.querySelector('main')?.innerHTML ?? '';
	export const api = { hydrate, unmount, flushSync, Self, run };
</script>

<Child {...values} />
