<script module>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Child from './Child.svelte';
	import Self from './main.svelte';
	const run = { source: '' };
</script>

<script>
	let { values = {
		s0: "a.png 1x, b.png 2x",
		s1: "a.png 1x, b.png 2x",
		s2: "a.png 1x",
		s3: "a.png, b.png 2x",
		s4: "a.png",
		s5: "a.png 100w"
	} } = $props();
	// the server output, before hydration changes it
	if (typeof document !== 'undefined') run.source ||= document.querySelector('main')?.innerHTML ?? '';
	export const api = { hydrate, unmount, flushSync, Self, run };
</script>

<Child {...values} />
