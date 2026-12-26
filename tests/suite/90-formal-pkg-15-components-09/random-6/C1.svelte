<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound } from './page.js';
	import C2 from './C2.svelte';

	let { at, p0: x1 } = $props();
	let x0 = $state(0);
	onDestroy(() => console.log(`${at}: teardown 2`));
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
<C2 at="{at}.0" p0={1} bind:this={() => null, bound(`${at}.0`)} />
{#if x0}
	<C2 at="{at}.1.0.0" p0={0} bind:this={() => null, bound(`${at}.1.0.0`)} />
{/if}
