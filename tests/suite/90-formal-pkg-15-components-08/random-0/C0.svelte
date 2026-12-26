<svelte:options runes={true} />

<script>
	import { callback, instances, read, teardown } from './page.js';
	import C1 from './C1.svelte';

	let { at, p0: x0 } = $props();
	let x1 = $state(1);
	let x2 = $state(0);
	x1 += 1;
	read(at, 1, x1);
	instances.set(at, { get: [() => x0, () => x1, () => x2], set: [(v) => (x0 = v), (v) => (x1 = v), (v) => (x2 = v)] });
</script>

<b id={at}></b>
<i
	id="{at}.0"
	{@attach () => {
		callback(`${at}.0`, 0);
		read(at, 1, x1);
		return () => teardown(`${at}.0`, 0);
	}}
></i>
{#if x1}
	{#if x2}
		<C1 at="{at}.1.0.0.0.0" p0={1} />
	{/if}
{/if}
