<script module>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Child from './Child.svelte';
	import Self from './main.svelte';
	const run = { source: '' };
</script>

<script>
	let { values = {
		v: "server",
		c: true,
		o: { id: "o" },
		act: (/** @type {any} */ node) => { (/** @type {any} */ (globalThis)).__formal_pkg_02_markup_15?.push(node); }
	} } = $props();
	// the server output, before hydration changes it
	if (typeof document !== 'undefined') run.source ||= document.querySelector('main')?.innerHTML ?? '';
	export const api = { hydrate, unmount, flushSync, Self, run };
</script>

<Child {...values} />
