<script module>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Child from './Child.svelte';
	import Self from './main.svelte';
	const run = { source: '' };
</script>

<script>
	let { values = { u0: "a.png", u1: "b.png", u2: "x/../d.png", u3: "https://a.test", u4: "e.png#1", u5: "f g.png" } } = $props();
	// the server output, before hydration changes it
	if (typeof document !== 'undefined') run.source ||= document.querySelector('main')?.innerHTML ?? '';
	export const api = { hydrate, unmount, flushSync, Self, run };
</script>

<Child {...values} />
