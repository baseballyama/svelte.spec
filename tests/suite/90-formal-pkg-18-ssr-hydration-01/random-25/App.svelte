<script>
	import { hydratable } from 'svelte';
	import Child from './Child.svelte';
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p, q = '' } = $props();
	const c = hydratable("k", () => [q, '']);
</script>

<b>{p}-{c.length}</b><Child w={p} v={c.length} />{#each ['x', 'y'] as i0}<p>{p}-{q}</p>{/each}
