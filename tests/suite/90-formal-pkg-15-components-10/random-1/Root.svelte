<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number, read } from './page.svelte.js';
	import C1_0 from './C1_0.svelte';
	import C1_1 from './C1_1.svelte';
	import C26 from './C26.svelte';
	import C31 from './C31.svelte';
	import C47_0 from './C47_0.svelte';
	import C47_1 from './C47_1.svelte';

	export const instance = number();
	onDestroy(() => log.push('c0 teardown'));
	const d1 = {
		get current() {
			return [C1_0, C1_1][read(0)[0]];
		}
	};
	const d47 = {
		get current() {
			return [C47_0, C47_1][read(0)[0]];
		}
	};
</script>

<d1.current p0={read(1)} p1={read(3)} p2={read(5)} bind:this={bound[1]} />
<C26 p0={read(0)} p1={read(3)} p2={read(5)} bind:this={bound[26]} />
<C31 p0={read(1)} p1={read(4)} p2={read(6)} bind:this={bound[31]} />
{#if read(4).length}
	<d47.current p0={read(1)} p1={read(3)} p2={read(5)} bind:this={bound[47]} />
{/if}
