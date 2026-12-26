<svelte:options runes={true} />

<script>
	import { callback, instances, read, run, slow, teardown } from './page.js';
	import C1 from './C1.svelte';

	let { at, p0: x0 } = $props();
	let x1 = $state(0);
	let x2 = $state(0);
	$effect(() => {
		callback(at, 3);
		read(at, 2, x2);
		return 1;
	});
	instances.set(at, { get: [() => x0, () => x1, () => x2], set: [(v) => (x0 = v), (v) => (x1 = v), (v) => (x2 = v)] });
</script>

<b id={at}></b>
{#if x1}
	<C1 at="{at}.0.0.0" p0={1} />
	<i
		id="{at}.0.0.1"
		out:slow
		{@attach () => {
			callback(`${at}.0.0.1`, 0);
			read(at, 2, x2);
			return () => teardown(`${at}.0.0.1`, 0);
		}}
		{@attach () => {
			callback(`${at}.0.0.1`, 1);
			read(at, 0, x0);
			return 1;
		}}
	></i>
{/if}
{#if x2}
	<i
		id="{at}.1.0.0"
		use:run={async () => {
			callback(`${at}.1.0.0`, 0);
			return { destroy: () => teardown(`${at}.1.0.0`, 0) };
		}}
	></i>
{/if}
