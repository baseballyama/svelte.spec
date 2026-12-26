<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound } from './page.js';
	import C0 from './C0.svelte';

	let { at } = $props();
	let x0 = $state(1);
	let x1 = $state(1);
	onDestroy(() => console.log(`${at}: teardown 2`));
	export function off0() {
		x0 = 0;
	}
	export function on0() {
		x0 = 1;
	}
	export function off1() {
		x1 = 0;
	}
	export function on1() {
		x1 = 1;
	}
</script>

<b id={at}></b>
{#if x0}
	<i id="{at}.0.0.0"></i>
	{#if x1}
		<i id="{at}.0.0.1.0.0"></i>
	{:else}
		<i id="{at}.0.0.1.1.0"></i>
		<i id="{at}.0.0.1.1.1"></i>
	{/if}
{:else}
	<C0 at="{at}.0.1.0" bind:this={() => null, bound(`${at}.0.1.0`)} />
{/if}
<i id="{at}.1"></i>
{#if x1}
	<C0 at="{at}.2.0.0" bind:this={() => null, bound(`${at}.2.0.0`)} />
	<i id="{at}.2.0.1"></i>
{/if}
