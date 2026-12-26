<svelte:options runes={true} />

<script>
	import { onMount } from 'svelte';
	import { callback, instances, read, run, teardown } from './page.js';
	import C2 from './C2.svelte';

	let { at, p0: x0 } = $props();
	let x1 = $state(0);
	let x2 = $state(1);
	onMount(async () => {
		callback(at, 3);
		return () => teardown(at, 3, ['.0.0.1.0.0', '.0.0.1.1.0']);
	});
	$effect(() => {
		callback(at, 4);
		read(at, 0, x0);
		return () => teardown(at, 4, ['.0.0.1.0.0', '.0.0.1.1.0']);
	});
	$effect(() => {
		callback(at, 5);
		read(at, 0, x0);
		return () => teardown(at, 5, ['.0.0.1.0.0', '.0.0.1.1.0']);
	});
	instances.set(at, { get: [() => x0, () => x1, () => x2], set: [(v) => (x0 = v), (v) => (x1 = v), (v) => (x2 = v)] });
</script>

<b id={at}></b>
{#if x2}
	<C2 at="{at}.0.0.0" p0={0} />
	{#if x1}
		<i
			id="{at}.0.0.1.0.0"
			use:run={() => {
				callback(`${at}.0.0.1.0.0`, 0);
				x1 = 0;
				read(at, 0, x0);
			}}
		></i>
	{:else}
		<i
			id="{at}.0.0.1.1.0"
			{@attach () => {
				callback(`${at}.0.0.1.1.0`, 0);
				read(at, 2, x2);
				return () => teardown(`${at}.0.0.1.1.0`, 0);
			}}
		></i>
		<C2 at="{at}.0.0.1.1.1" p0={1} />
	{/if}
{/if}
