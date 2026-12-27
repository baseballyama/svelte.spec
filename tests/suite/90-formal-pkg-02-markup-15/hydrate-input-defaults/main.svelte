<script module>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Child from './Child.svelte';
	import Self from './main.svelte';
	const run = { source: '' };
</script>

<script>
	let { values = { v: "x", c: true, o: { value: "o", title: "t" } } } = $props();
	// the server output, before hydration changes it
	if (typeof document !== 'undefined') run.source ||= document.querySelector('main')?.innerHTML ?? '';
	export const api = { hydrate, unmount, flushSync, Self, run };
</script>

<Child {...values} />
