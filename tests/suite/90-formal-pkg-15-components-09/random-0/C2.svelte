<svelte:options runes={true} />

<script>
	import { onMount } from 'svelte';
	import { bound, slow } from './page.js';
	import C0 from './C0.svelte';

	let { at, p0: x1 } = $props();
	let x0 = $state(0);
	onMount(() => {
		console.log(`${at}: callback 2`);
		console.log(`${at}: x1 is ${x1}`);
		return () => console.log(`${at}: teardown 2`);
	});
	$effect(() => {
		console.log(`${at}: callback 3`);
		console.log(`${at}: x1 is ${x1}`);
		return () => console.log(`${at}: teardown 3`);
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
{#if x1}
	{#if x0}
		<C0 at="{at}.1.0.0.0.0" p0={1} bind:this={() => null, bound(`${at}.1.0.0.0.0`)} />
		<i id="{at}.1.0.0.0.1"></i>
	{:else}
		<i id="{at}.1.0.0.1.0"></i>
		<i id="{at}.1.0.0.1.1" out:slow></i>
	{/if}
{:else}
	<C0 at="{at}.1.1.0" p0={0} bind:this={() => null, bound(`${at}.1.1.0`)} />
	{#if x1}
		<i id="{at}.1.1.1.0.0"></i>
		<i id="{at}.1.1.1.0.1" out:slow></i>
	{:else}
		<i id="{at}.1.1.1.1.0"></i>
	{/if}
{/if}
