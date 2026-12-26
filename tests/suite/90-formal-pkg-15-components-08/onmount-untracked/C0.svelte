<svelte:options runes={true} />

<script>
	import { onMount } from 'svelte';
	import { callback, instances, read, run, teardown } from './page.js';
	import C1 from './C1.svelte';

	let { at } = $props();
	let x0 = $state(1);
	let x1 = $state(2);
	onMount(() => {
		callback(at, 2, ['.0']);
		read(at, 0, x0);
		x0 += 1;
		read(at, 0, x0);
		return () => teardown(at, 2, ['.0']);
	});
	onMount(async () => {
		callback(at, 3, ['.0']);
		read(at, 1, x1);
		return () => teardown(at, 3, ['.0']);
	});
	$effect(() => {
		callback(at, 4, ['.0']);
		read(at, 0, x0);
		read(at, 1, x1);
		return () => teardown(at, 4, ['.0']);
	});
	instances.set(at, { get: [() => x0, () => x1], set: [(v) => (x0 = v), (v) => (x1 = v)] });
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
<C1 at="{at}.1" p0={3} />
