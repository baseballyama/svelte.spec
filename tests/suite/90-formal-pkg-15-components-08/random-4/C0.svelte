<svelte:options runes={true} />

<script>
	import { onMount } from 'svelte';
	import { callback, instances, run, slow, teardown } from './page.js';

	let { at, p0: x0 } = $props();
	let x1 = $state(1);
	let x2 = $state(0);
	onMount(() => {
		callback(at, 3, ['.0', '.1']);
		return () => teardown(at, 3, ['.0', '.1']);
	});
	instances.set(at, { get: [() => x0, () => x1, () => x2], set: [(v) => (x0 = v), (v) => (x1 = v), (v) => (x2 = v)] });
</script>

<b id={at}></b>
<i
	id="{at}.0"
	out:slow
></i>
<i
	id="{at}.1"
	out:slow
	use:run={() => {
		callback(`${at}.1`, 0);
		x2 += 1;
		return { destroy: () => teardown(`${at}.1`, 0) };
	}}
	use:run={() => {
		callback(`${at}.1`, 1);
		x2 = 1;
	}}
></i>
