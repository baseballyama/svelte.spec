<svelte:options runes={true} />

<script>
	import { onMount } from 'svelte';
	import { callback, instances, read } from './page.js';

	let { at, p0: x0 } = $props();
	onMount(() => {
		callback(at, 1);
		read(at, 0, x0);
		x0 = 7;
	});
	$effect(() => {
		callback(at, 2);
		read(at, 0, x0);
	});
	instances.set(at, { get: [() => x0], set: [(v) => (x0 = v)] });
</script>

<b id={at}></b>
