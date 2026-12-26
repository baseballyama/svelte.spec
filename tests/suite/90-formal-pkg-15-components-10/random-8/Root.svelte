<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number, read } from './page.svelte.js';
	import C1_0 from './C1_0.svelte';
	import C1_1 from './C1_1.svelte';
	import C16 from './C16.svelte';
	import C31 from './C31.svelte';
	import C36_0 from './C36_0.svelte';
	import C36_1 from './C36_1.svelte';
	import C39_0 from './C39_0.svelte';
	import C39_1 from './C39_1.svelte';

	export const instance = number();
	onDestroy(() => log.push('c0 teardown'));
	const d1 = {
		get current() {
			return [C1_0, C1_1][read(0)[0]];
		}
	};
	const d36 = {
		get current() {
			return [C36_0, C36_1][read(2)[0]];
		}
	};
	const d39 = {
		get current() {
			return [C39_0, C39_1][read(0)[0]];
		}
	};
</script>

<d1.current p0={read(1)} p1={read(3)} p2={read(5)} bind:this={bound[1]} />
<C16 p0={read(1)} p1={read(3)} p2={read(5)} bind:this={bound[16]} />
{#if read(4).length}
	<C31 p0={read(0)} p1={read(4)} p2={read(6)} bind:this={bound[31]} />
	{#if read(4).length}
		<d36.current p0={read(1)} p1={read(3)} p2={read(6)} bind:this={bound[36]} />
	{/if}
{/if}
<d39.current p0={read(2)} p1={read(4)} p2={read(5)} bind:this={bound[39]} />
