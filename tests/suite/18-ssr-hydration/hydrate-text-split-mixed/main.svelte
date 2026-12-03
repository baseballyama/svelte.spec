<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let value = $state('x'.repeat(70000));
	export const api = { hydrate, unmount, flushSync, Self };
	export function set(v) {
		value = v;
	}
</script>

<p>start {value} end</p>
