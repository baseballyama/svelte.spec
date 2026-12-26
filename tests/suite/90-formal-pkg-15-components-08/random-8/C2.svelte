<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { callback, instances, read, teardown } from './page.js';

	let { at, p0: x0 } = $props();
	let x1 = $state(0);
	let x2 = $state(0);
	onDestroy(() => teardown(at, 3, ['.0']));
	x1 += 1;
	x0 = 1;
	instances.set(at, { get: [() => x0, () => x1, () => x2], set: [(v) => (x0 = v), (v) => (x1 = v), (v) => (x2 = v)] });
</script>

<b id={at}></b>
<i
	id="{at}.0"
	{@attach () => {
		callback(`${at}.0`, 0);
		read(at, 2, x2);
		return () => teardown(`${at}.0`, 0);
	}}
></i>
