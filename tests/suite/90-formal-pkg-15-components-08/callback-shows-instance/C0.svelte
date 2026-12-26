<svelte:options runes={true} />

<script>
	import { onMount } from 'svelte';
	import { callback, instances, read, teardown } from './page.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';

	let { at } = $props();
	let x0 = $state(0);
	let x1 = $state(1);
	onMount(() => {
		callback(at, 2);
		x0 = 1;
		return () => teardown(at, 2);
	});
	$effect(() => {
		callback(at, 3);
		read(at, 0, x0);
		return () => teardown(at, 3);
	});
	instances.set(at, { get: [() => x0, () => x1], set: [(v) => (x0 = v), (v) => (x1 = v)] });
</script>

<b id={at}></b>
{#if x0}
	<C1 at="{at}.0.0.0" />
{/if}
{#if x1}
	<C2 at="{at}.1.0.0" />
{/if}
