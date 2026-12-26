<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { callback, instances, read, run, slow, teardown } from './page.js';

	let { at, p0: x0 } = $props();
	let x1 = $state(1);
	let x2 = $state(1);
	onDestroy(() => teardown(at, 3, ['.0', '.1']));
	instances.set(at, { get: [() => x0, () => x1, () => x2], set: [(v) => (x0 = v), (v) => (x1 = v), (v) => (x2 = v)] });
</script>

<b id={at}></b>
<i
	id="{at}.0"
></i>
<i
	id="{at}.1"
	out:slow
	use:run={async () => {
		callback(`${at}.1`, 0);
		return { destroy: () => teardown(`${at}.1`, 0) };
	}}
	{@attach () => {
		callback(`${at}.1`, 1);
		read(at, 1, x1);
		return () => teardown(`${at}.1`, 1);
	}}
></i>
