<svelte:options runes={true} />

<script>
	import { onDestroy, onMount } from 'svelte';
	import { callback, instances, read, run, teardown } from './page.js';

	let { at } = $props();
	let x0 = $state(5);
	onMount(() => {
		callback(at, 1, ['.0']);
		read(at, 0, x0);
		return () => teardown(at, 1, ['.0']);
	});
	onDestroy(() => teardown(at, 2, ['.0']));
	$effect(() => {
		callback(at, 3, ['.0']);
		read(at, 0, x0);
		return () => teardown(at, 3, ['.0']);
	});
	instances.set(at, { get: [() => x0], set: [(v) => (x0 = v)] });
</script>

<b id={at}></b>
<i
	id="{at}.0"
	use:run={() => {
		callback(`${at}.0`, 0);
		read(at, 0, x0);
		return { destroy: () => teardown(`${at}.0`, 0) };
	}}
	{@attach () => {
		callback(`${at}.0`, 1);
		read(at, 0, x0);
		return () => teardown(`${at}.0`, 1);
	}}
></i>
