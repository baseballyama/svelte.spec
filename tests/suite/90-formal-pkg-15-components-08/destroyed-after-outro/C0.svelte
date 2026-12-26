<svelte:options runes={true} />

<script>
	import { onDestroy, onMount } from 'svelte';
	import { callback, instances, run, slow, teardown } from './page.js';
	import C1 from './C1.svelte';

	let { at } = $props();
	let x0 = $state(1);
	onMount(() => {
		callback(at, 1, ['.0']);
		return () => teardown(at, 1, ['.0', '.1.0.0']);
	});
	onDestroy(() => teardown(at, 2, ['.0', '.1.0.0']));
	instances.set(at, { get: [() => x0], set: [(v) => (x0 = v)] });
</script>

<b id={at}></b>
<i
	id="{at}.0"
	out:slow
></i>
{#if x0}
	<i
		id="{at}.1.0.0"
		out:slow
		use:run={() => {
			callback(`${at}.1.0.0`, 0);
			return { destroy: () => teardown(`${at}.1.0.0`, 0) };
		}}
	></i>
	<C1 at="{at}.1.0.1" />
{/if}
