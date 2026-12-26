<svelte:options runes={true} />

<script>
	import { onDestroy, onMount } from 'svelte';
	import { callback, instances, read, teardown } from './page.js';
	import C2 from './C2.svelte';

	let { at } = $props();
	let x0 = $state(4);
	read(at, 0, x0);
	onMount(() => {
		callback(at, 2, ['.0']);
		read(at, 0, x0);
		return () => teardown(at, 2, ['.0']);
	});
	onDestroy(() => teardown(at, 3, ['.0']));
	instances.set(at, { get: [() => x0], set: [(v) => (x0 = v)] });
</script>

<b id={at}></b>
<i
	id="{at}.0"
></i>
<C2 at="{at}.1" />
