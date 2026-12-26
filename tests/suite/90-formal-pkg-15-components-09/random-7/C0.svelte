<svelte:options runes={true} />

<script>
	import { bound } from './page.js';
	import C1 from './C1.svelte';

	let { at, p0: x1 } = $props();
	let x0 = $state(1);
	$effect(() => {
		console.log(`${at}: callback 2`);
		console.log(`${at}: x1 is ${x1}`);
		return () => console.log(`${at}: teardown 2`);
	});
	export function a0() {
		x0 = 0;
	}
	export function a1() {
		x0 = 1;
		console.log(`${at}: x1 is ${x1}`);
	}
	export function b0() {
		x1 = 0;
	}
	export function b1() {
		x1 = 1;
	}
</script>

<b id={at}></b>
<i id="{at}.0"></i>
{#if x0}
	<C1 at="{at}.1.0.0" p0={0} bind:this={() => null, bound(`${at}.1.0.0`)} />
	<C1 at="{at}.1.0.1" p0={0} bind:this={() => null, bound(`${at}.1.0.1`)} />
{:else}
	{#if x0}
		<i id="{at}.1.1.0.0.0"></i>
		<i id="{at}.1.1.0.0.1"></i>
	{/if}
{/if}
