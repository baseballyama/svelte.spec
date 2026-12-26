<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound } from './page.js';
	import C1 from './C1.svelte';

	let { at, p0: x1 } = $props();
	let x0 = $state(1);
	onDestroy(() => console.log(`${at}: teardown 2`));
	$effect(() => {
		console.log(`${at}: callback 3`);
		console.log(`${at}: x0 is ${x0}`);
		return () => console.log(`${at}: teardown 3`);
	});
	export const answer = 42;
	export function show() {
		console.log(`${at}: x0 is ${x0}`);
		console.log(`${at}: x1 is ${x1}`);
	}
	export function hide() {
		x0 = 0;
		console.log(`${at}: x0 is ${x0}`);
	}
</script>

<b id={at}></b>
{#if x0}
	<i id="{at}.0.0.0"></i>
{:else}
	<i id="{at}.0.1.0"></i>
	<i id="{at}.0.1.1"></i>
{/if}
<C1 at="{at}.1" p0={7} bind:this={() => null, bound(`${at}.1`)} />
<C1 at="{at}.2" p0={8} bind:this={() => null, bound(`${at}.2`)} />
