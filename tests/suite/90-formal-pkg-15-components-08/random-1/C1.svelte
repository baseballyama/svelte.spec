<svelte:options runes={true} />

<script>
	import { instances, read } from './page.js';
	import C2 from './C2.svelte';

	let { at, p0: x0 } = $props();
	let x1 = $state(1);
	let x2 = $state(0);
	x1 = 0;
	x2 += 1;
	read(at, 0, x0);
	read(at, 0, x0);
	instances.set(at, { get: [() => x0, () => x1, () => x2], set: [(v) => (x0 = v), (v) => (x1 = v), (v) => (x2 = v)] });
</script>

<b id={at}></b>
{#if x1}
	{#if x0}
		<C2 at="{at}.0.0.0.0.0" p0={0} />
		<C2 at="{at}.0.0.0.0.1" p0={0} />
	{/if}
	<C2 at="{at}.0.0.1" p0={1} />
{/if}
