<svelte:options runes={true} />

<script>
	import { onMount } from 'svelte';
	import { callback, instances, read, slow, teardown } from './page.js';
	import C1 from './C1.svelte';

	let { at, p0: x0 } = $props();
	let x1 = $state(1);
	let x2 = $state(1);
	$effect(() => {
		callback(at, 3);
		read(at, 1, x1);
		x2 = 1;
		return () => teardown(at, 3, ['.0.0.1.0.0']);
	});
	onMount(() => {
		callback(at, 4);
		x1 += 1;
		return () => teardown(at, 4, ['.0.0.1.0.0']);
	});
	read(at, 1, x1);
	x2 = 1;
	instances.set(at, { get: [() => x0, () => x1, () => x2], set: [(v) => (x0 = v), (v) => (x1 = v), (v) => (x2 = v)] });
</script>

<b id={at}></b>
{#if x1}
	<C1 at="{at}.0.0.0" p0={0} />
	{#if x1}
		<i
			id="{at}.0.0.1.0.0"
			out:slow
		></i>
	{/if}
{/if}
