<svelte:options runes={true} />

<script>
	import { onMount } from 'svelte';
	import { callback, instances, slow, teardown } from './page.js';

	let { at, p0: x0 } = $props();
	let x1 = $state(1);
	let x2 = $state(0);
	onMount(() => {
		callback(at, 3, ['.0']);
		return () => teardown(at, 3, ['.0']);
	});
	instances.set(at, { get: [() => x0, () => x1, () => x2], set: [(v) => (x0 = v), (v) => (x1 = v), (v) => (x2 = v)] });
</script>

<b id={at}></b>
<i
	id="{at}.0"
	out:slow
></i>
