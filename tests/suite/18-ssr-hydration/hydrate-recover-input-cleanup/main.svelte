<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	export const api = { hydrate, unmount, flushSync, Self };
	let v = $state('a');
</script>

<input value={v} /><p>{v}</p>
<button onclick={() => (v += 'b')}>change</button>
