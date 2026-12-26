<svelte:options runes={true} />

<script>
	import { onDestroy, onMount } from 'svelte';
	import { callback, instances, run, teardown } from './page.js';
	import C1 from './C1.svelte';

	let { at } = $props();
	let x0 = $state(1);
	onMount(() => {
		callback(at, 1, ['.0']);
		return () => teardown(at, 1, ['.0']);
	});
	onDestroy(() => teardown(at, 2, ['.0']));
	instances.set(at, { get: [() => x0], set: [(v) => (x0 = v)] });
</script>

<b id={at}></b>
<i
	id="{at}.0"
	use:run={() => {
		callback(`${at}.0`, 0);
		x0 = 0;
		return { destroy: () => teardown(`${at}.0`, 0) };
	}}
></i>
{#if x0}
	<C1 at="{at}.1.0.0" />
{:else}
	<C1 at="{at}.1.1.0" />
{/if}
<C1 at="{at}.2" />
