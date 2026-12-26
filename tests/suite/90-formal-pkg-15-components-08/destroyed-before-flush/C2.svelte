<svelte:options runes={true} />

<script>
	import { onDestroy, onMount } from 'svelte';
	import { callback, instances, teardown } from './page.js';
	import C1 from './C1.svelte';

	let { at } = $props();
	let x0 = $state(1);
	onMount(() => {
		callback(at, 1);
		return () => teardown(at, 1);
	});
	onDestroy(() => teardown(at, 2));
	instances.set(at, { get: [() => x0], set: [(v) => (x0 = v)] });
</script>

<b id={at}></b>
<C1 at="{at}.0" />
{#if x0}
	<C1 at="{at}.1.0.0" />
	{#if x0}
		<C1 at="{at}.1.0.1.0.0" />
	{/if}
{:else}
	<C1 at="{at}.1.1.0" />
{/if}
