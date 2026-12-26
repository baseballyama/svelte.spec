<svelte:options runes={true} />

<script>
	import { onMount } from 'svelte';
	import { callback, instances, read, teardown } from './page.js';

	let { at, p0: x1 } = $props();
	let x0 = $state(10);
	onMount(() => {
		callback(at, 2, ['.0']);
		read(at, 0, x0);
		read(at, 1, x1);
		return () => teardown(at, 2, ['.0']);
	});
	$effect(() => {
		callback(at, 3, ['.0']);
		read(at, 0, x0);
		read(at, 1, x1);
		return () => teardown(at, 3, ['.0']);
	});
	instances.set(at, { get: [() => x0, () => x1], set: [(v) => (x0 = v), (v) => (x1 = v)] });
</script>

<b id={at}></b>
<i
	id="{at}.0"
	{@attach () => {
		callback(`${at}.0`, 0);
		read(at, 1, x1);
	}}
></i>
