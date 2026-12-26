<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number, read } from './page.svelte.js';
	import C1_0 from './C1_0.svelte';
	import C1_1 from './C1_1.svelte';
	import C20_0 from './C20_0.svelte';
	import C20_1 from './C20_1.svelte';
	import C52_0 from './C52_0.svelte';
	import C52_1 from './C52_1.svelte';

	export const instance = number();
	onDestroy(() => log.push('c0 teardown'));
	const d1 = {
		get current() {
			return [C1_0, C1_1][read(0)[0]];
		}
	};
	const d20 = {
		get current() {
			return [C20_0, C20_1][read(2)[0]];
		}
	};
	const d52 = {
		get current() {
			return [C52_0, C52_1][read(1)[0]];
		}
	};
</script>

<d1.current p0={read(1)} p1={read(3)} p2={read(5)} bind:this={bound[1]} />
<d20.current p0={read(0)} p1={read(3)} p2={read(6)} bind:this={bound[20]} />
<d52.current p0={read(0)} p1={read(3)} p2={read(6)} bind:this={bound[52]} />
