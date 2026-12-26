<svelte:options runes={true} />

<script>
	import { onDestroy, onMount } from 'svelte';
	import { callback, instances, teardown } from './page.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';

	let { at } = $props();
	let x0 = $state(1);
	let x1 = $state(1);
	onMount(() => {
		callback(at, 2);
		return () => teardown(at, 2);
	});
	onDestroy(() => teardown(at, 3));
	instances.set(at, { get: [() => x0, () => x1], set: [(v) => (x0 = v), (v) => (x1 = v)] });
</script>

<b id={at}></b>
<C1 at="{at}.0" />
{#if x0}
	<C2 at="{at}.1.0.0" />
	{#if x1}
		<C3 at="{at}.1.0.1.0.0" />
	{/if}
{:else}
	<C4 at="{at}.1.1.0" />
{/if}
<C1 at="{at}.2" />
