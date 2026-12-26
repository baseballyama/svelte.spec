<svelte:options runes={true} />

<script>
	import { onMount } from 'svelte';
	import { callback, instances, read, teardown } from './page.js';

	let { at, p0: x0 } = $props();
	let x1 = $state(1);
	let x2 = $state(0);
	$effect(() => {
		callback(at, 3, ['.0']);
		read(at, 0, x0);
		return 1;
	});
	onMount(() => {
		callback(at, 4, ['.0']);
		return () => teardown(at, 4, ['.0']);
	});
	$effect(async () => {
		callback(at, 5, ['.0']);
		read(at, 0, x0);
		return () => teardown(at, 5, ['.0']);
	});
	instances.set(at, { get: [() => x0, () => x1, () => x2], set: [(v) => (x0 = v), (v) => (x1 = v), (v) => (x2 = v)] });
</script>

<b id={at}></b>
<i
	id="{at}.0"
	{@attach () => {
		callback(`${at}.0`, 0);
		read(at, 2, x2);
		return 1;
	}}
></i>
