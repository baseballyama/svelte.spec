<svelte:options runes={true} />

<script>
	import { onMount } from 'svelte';
	import { callback, instances, read, teardown } from './page.js';

	let { at, p0: x0 } = $props();
	let x1 = $state(1);
	let x2 = $state(1);
	onMount(() => {
		callback(at, 3, ['.0', '.1']);
		return () => teardown(at, 3, ['.0', '.1']);
	});
	$effect(() => {
		callback(at, 4, ['.0', '.1']);
		read(at, 0, x0);
		x1 = 1;
		return () => teardown(at, 4, ['.0', '.1']);
	});
	instances.set(at, { get: [() => x0, () => x1, () => x2], set: [(v) => (x0 = v), (v) => (x1 = v), (v) => (x2 = v)] });
</script>

<b id={at}></b>
<i
	id="{at}.0"
	{@attach () => {
		callback(`${at}.0`, 0);
		read(at, 1, x1);
		return () => teardown(`${at}.0`, 0);
	}}
></i>
<i
	id="{at}.1"
></i>
