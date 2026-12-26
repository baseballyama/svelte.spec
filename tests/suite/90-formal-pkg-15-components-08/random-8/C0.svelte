<svelte:options runes={true} />

<script>
	import { onMount } from 'svelte';
	import { callback, instances, read } from './page.js';
	import C1 from './C1.svelte';

	let { at, p0: x0 } = $props();
	let x1 = $state(1);
	let x2 = $state(0);
	$effect(() => {
		callback(at, 3);
		read(at, 0, x0);
	});
	onMount(() => {
		callback(at, 4);
		return 1;
	});
	instances.set(at, { get: [() => x0, () => x1, () => x2], set: [(v) => (x0 = v), (v) => (x1 = v), (v) => (x2 = v)] });
</script>

<b id={at}></b>
{#if x2}
	<C1 at="{at}.0.0.0" p0={1} />
{/if}
