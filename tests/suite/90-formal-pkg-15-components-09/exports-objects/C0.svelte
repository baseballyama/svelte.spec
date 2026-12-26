<svelte:options runes={true} />

<script>
	import { bound } from './page.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';

	let { at } = $props();
	let x0 = $state(1);
	export function off() {
		x0 = 0;
	}
	export function on() {
		x0 = 1;
	}
</script>

<b id={at}></b>
<C1 at="{at}.0" bind:this={() => null, bound(`${at}.0`)} />
<C1 at="{at}.1" bind:this={() => null, bound(`${at}.1`)} />
{#if x0}
	<C1 at="{at}.2.0.0" bind:this={() => null, bound(`${at}.2.0.0`)} />
	<C2 at="{at}.2.0.1" bind:this={() => null, bound(`${at}.2.0.1`)} />
{/if}
