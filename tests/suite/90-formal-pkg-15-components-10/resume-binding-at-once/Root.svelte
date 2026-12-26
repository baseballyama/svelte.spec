<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number, read } from './page.svelte.js';
	import C7 from './C7.svelte';

	export const instance = number();
	onDestroy(() => log.push('c0 teardown'));
</script>

<C7 p0={read(0)} p1={read(1)} bind:this={bound[7]} />
