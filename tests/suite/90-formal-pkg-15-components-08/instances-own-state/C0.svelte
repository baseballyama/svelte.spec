<svelte:options runes={true} />

<script>
	import { instances } from './page.js';
	import C1 from './C1.svelte';

	let { at } = $props();
	let x0 = $state(1);
	instances.set(at, { get: [() => x0], set: [(v) => (x0 = v)] });
</script>

<b id={at}></b>
<C1 at="{at}.0" p0={1} />
<C1 at="{at}.1" p0={2} />
{#if x0}
	<C1 at="{at}.2.0.0" p0={3} />
{/if}
