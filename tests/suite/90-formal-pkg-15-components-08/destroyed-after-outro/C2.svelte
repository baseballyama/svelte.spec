<svelte:options runes={true} />

<script>
	import { onDestroy, onMount } from 'svelte';
	import { callback, instances, run, teardown } from './page.js';

	let { at } = $props();
	let x0 = $state(1);
	onMount(() => {
		callback(at, 1, ['.0', '.2']);
		return () => teardown(at, 1, ['.0', '.1.0.0', '.1.0.1.0.0', '.2']);
	});
	onDestroy(() => teardown(at, 2, ['.0', '.1.0.0', '.1.0.1.0.0', '.2']));
	$effect(() => {
		callback(at, 3, ['.0', '.2']);
		return () => teardown(at, 3, ['.0', '.1.0.0', '.1.0.1.0.0', '.2']);
	});
	instances.set(at, { get: [() => x0], set: [(v) => (x0 = v)] });
</script>

<b id={at}></b>
<i
	id="{at}.0"
></i>
{#if x0}
	<i
		id="{at}.1.0.0"
		use:run={() => {
			callback(`${at}.1.0.0`, 0);
			return { destroy: () => teardown(`${at}.1.0.0`, 0) };
		}}
	></i>
	{#if x0}
		<i
			id="{at}.1.0.1.0.0"
		></i>
	{/if}
{/if}
<i
	id="{at}.2"
></i>
