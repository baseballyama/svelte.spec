<svelte:options runes={true} />

<script>
	import { callback, instances, read, teardown } from './page.js';
	import C2 from './C2.svelte';

	let { at, p0: x0 } = $props();
	let x1 = $state(0);
	let x2 = $state(0);
	$effect(() => {
		callback(at, 3);
		read(at, 2, x2);
		return 1;
	});
	$effect(() => {
		callback(at, 4);
		read(at, 1, x1);
		x2 = 1;
		return () => teardown(at, 4);
	});
	x1 = 0;
	instances.set(at, { get: [() => x0, () => x1, () => x2], set: [(v) => (x0 = v), (v) => (x1 = v), (v) => (x2 = v)] });
</script>

<b id={at}></b>
<C2 at="{at}.0" p0={0} />
{#if x1}
	<C2 at="{at}.1.0.0" p0={0} />
{/if}
