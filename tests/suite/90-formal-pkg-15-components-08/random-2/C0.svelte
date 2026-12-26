<svelte:options runes={true} />

<script>
	import { instances } from './page.js';
	import C1 from './C1.svelte';

	let { at, p0: x0 } = $props();
	let x1 = $state(1);
	let x2 = $state(0);
	x2 += 1;
	x1 = 0;
	instances.set(at, { get: [() => x0, () => x1, () => x2], set: [(v) => (x0 = v), (v) => (x1 = v), (v) => (x2 = v)] });
</script>

<b id={at}></b>
<C1 at="{at}.0" p0={0} />
