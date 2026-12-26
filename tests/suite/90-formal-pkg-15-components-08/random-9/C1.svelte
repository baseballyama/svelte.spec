<svelte:options runes={true} />

<script>
	import { callback, instances, read, run, teardown } from './page.js';

	let { at, p0: x0 } = $props();
	let x1 = $state(1);
	let x2 = $state(0);
	x1 = 0;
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
	use:run={() => {
		callback(`${at}.1`, 0);
		read(at, 2, x2);
		return 1;
	}}
></i>
