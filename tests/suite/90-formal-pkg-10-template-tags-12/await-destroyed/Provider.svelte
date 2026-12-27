<script>
	import { setContext } from 'svelte';
	import Inner from './Inner.svelte';

	let { contexts } = $props();
	// svelte-ignore state_referenced_locally
	for (const key in contexts) setContext(Number(key), contexts[key]);
</script>

<Inner />
