<svelte:options runes={true} />

<script>
	import { onDestroy, onMount } from 'svelte';
	import { callback, instances, teardown } from './page.js';
	import C1 from './C1.svelte';

	let { at } = $props();
	onMount(() => {
		callback(at, 0);
		return () => teardown(at, 0);
	});
	onDestroy(() => teardown(at, 1));
	instances.set(at, { get: [], set: [] });
</script>

<b id={at}></b>
<C1 at="{at}.0" />
