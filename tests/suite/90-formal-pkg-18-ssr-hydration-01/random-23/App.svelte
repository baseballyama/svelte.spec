<script>
	import { hydratable } from 'svelte';
	import Child from './Child.svelte';
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p = 1 + 2, ...rest } = $props();
	const c = hydratable("<\/script>", () => [rest.x, 3]);
</script>

<p>{rest.x}-{p}</p><Child v={p} /><i>{runs}</i>
