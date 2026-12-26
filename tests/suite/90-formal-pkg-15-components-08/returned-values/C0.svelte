<svelte:options runes={true} />

<script>
	import { onMount } from 'svelte';
	import { callback, instances, run, teardown } from './page.js';

	let { at } = $props();
	onMount(() => {
		callback(at, 0, ['.0', '.1', '.2', '.3']);
	});
	$effect(() => {
		callback(at, 1, ['.0', '.1', '.2', '.3']);
	});
	onMount(() => {
		callback(at, 2, ['.0', '.1', '.2', '.3']);
		return 1;
	});
	$effect(() => {
		callback(at, 3, ['.0', '.1', '.2', '.3']);
		return 1;
	});
	onMount(async () => {
		callback(at, 4, ['.0', '.1', '.2', '.3']);
		return () => teardown(at, 4, ['.0', '.1', '.2', '.3']);
	});
	$effect(async () => {
		callback(at, 5, ['.0', '.1', '.2', '.3']);
		return () => teardown(at, 5, ['.0', '.1', '.2', '.3']);
	});
	onMount(() => {
		callback(at, 6, ['.0', '.1', '.2', '.3']);
		return () => teardown(at, 6, ['.0', '.1', '.2', '.3']);
	});
	$effect(() => {
		callback(at, 7, ['.0', '.1', '.2', '.3']);
		return () => teardown(at, 7, ['.0', '.1', '.2', '.3']);
	});
	instances.set(at, { get: [], set: [] });
</script>

<b id={at}></b>
<i
	id="{at}.0"
	use:run={() => {
		callback(`${at}.0`, 0);
	}}
	{@attach () => {
		callback(`${at}.0`, 1);
	}}
></i>
<i
	id="{at}.1"
	use:run={() => {
		callback(`${at}.1`, 0);
		return 1;
	}}
	{@attach () => {
		callback(`${at}.1`, 1);
		return 1;
	}}
></i>
<i
	id="{at}.2"
	use:run={async () => {
		callback(`${at}.2`, 0);
		return { destroy: () => teardown(`${at}.2`, 0) };
	}}
	{@attach async () => {
		callback(`${at}.2`, 1);
		return () => teardown(`${at}.2`, 1);
	}}
></i>
<i
	id="{at}.3"
	use:run={() => {
		callback(`${at}.3`, 0);
		return { destroy: () => teardown(`${at}.3`, 0) };
	}}
	{@attach () => {
		callback(`${at}.3`, 1);
		return () => teardown(`${at}.3`, 1);
	}}
></i>
