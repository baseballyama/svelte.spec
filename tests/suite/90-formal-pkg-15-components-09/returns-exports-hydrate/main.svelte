<svelte:options runes={true} />

<script>
	import { bound } from './page.js';
	import C1 from './C1.svelte';

	let { at } = $props();
	let x0 = $state(1);
	console.log(`${at}: x0 is ${x0}`);
	$effect(() => {
		console.log(`${at}: callback 2`);
		console.log(`${at}: x0 is ${x0}`);
		return () => console.log(`${at}: teardown 2`);
	});
	export const answer = 42;
	export function hide() {
		x0 = 0;
		console.log(`${at}: x0 is ${x0}`);
	}
	export function show() {
		x0 = 1;
		console.log(`${at}: x0 is ${x0}`);
	}
</script>

<b id={at}></b>
<C1 at="{at}.0" p0={6} bind:this={() => null, bound(`${at}.0`)} />
{#if x0}
	<i id="{at}.1.0.0"></i>
	<C1 at="{at}.1.0.1" p0={7} bind:this={() => null, bound(`${at}.1.0.1`)} />
{:else}
	<i id="{at}.1.1.0"></i>
{/if}
