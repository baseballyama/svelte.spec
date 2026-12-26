<svelte:options runes={true} />

<script>
	import { onMount } from 'svelte';
	import { callback, instances, teardown } from './page.js';
	import C2 from './C2.svelte';

	let { at, p0: x0 } = $props();
	let x1 = $state(1);
	let x2 = $state(0);
	onMount(() => {
		callback(at, 3);
		return () => teardown(at, 3);
	});
	instances.set(at, { get: [() => x0, () => x1, () => x2], set: [(v) => (x0 = v), (v) => (x1 = v), (v) => (x2 = v)] });
</script>

<b id={at}></b>
<C2 at="{at}.0" p0={0} />
