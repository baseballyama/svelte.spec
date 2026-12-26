<svelte:options runes={true} />

<script>
	import { onMount } from 'svelte';

	let { at, p0: x1 } = $props();
	let x0 = $state(0);
	onMount(() => {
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
{#if x1}
	{#if x1}
		<i id="{at}.0.0.0.0.0"></i>
		<i id="{at}.0.0.0.0.1"></i>
	{:else}
		<i id="{at}.0.0.0.1.0"></i>
	{/if}
{/if}
<i id="{at}.1"></i>
