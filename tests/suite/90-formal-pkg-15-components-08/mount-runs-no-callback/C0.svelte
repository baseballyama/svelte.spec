<svelte:options runes={true} />

<script>
	import { onDestroy, onMount } from 'svelte';
	import { callback, instances, read, run, teardown } from './page.js';
	import C1 from './C1.svelte';

	let { at } = $props();
	let x0 = $state(1);
	read(at, 0, x0);
	let x1 = $state(5);
	onMount(() => {
		callback(at, 3, ['.2']);
		read(at, 0, x0);
		return () => teardown(at, 3, ['.1.0.1', '.2']);
	});
	onDestroy(() => teardown(at, 4, ['.1.0.1', '.2']));
	$effect(() => {
		callback(at, 5, ['.2']);
		read(at, 0, x0);
		return () => teardown(at, 5, ['.1.0.1', '.2']);
	});
	instances.set(at, { get: [() => x0, () => x1], set: [(v) => (x0 = v), (v) => (x1 = v)] });
</script>

<b id={at}></b>
<C1 at="{at}.0" />
{#if x0}
	<C1 at="{at}.1.0.0" />
	<i
		id="{at}.1.0.1"
		{@attach () => {
			callback(`${at}.1.0.1`, 0);
			return () => teardown(`${at}.1.0.1`, 0);
		}}
	></i>
{/if}
<i
	id="{at}.2"
	use:run={() => {
		callback(`${at}.2`, 0);
		read(at, 0, x0);
		return { destroy: () => teardown(`${at}.2`, 0) };
	}}
	{@attach () => {
		callback(`${at}.2`, 1);
		read(at, 0, x0);
		return () => teardown(`${at}.2`, 1);
	}}
></i>
