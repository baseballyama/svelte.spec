<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound } from './page.js';
	import C1 from './C1.svelte';

	let { at } = $props();
	onDestroy(() => console.log(`${at}: teardown 0`));
</script>

<b id={at}></b>
<C1 at="{at}.0" bind:this={() => null, bound(`${at}.0`)} />
<C1 at="{at}.1" bind:this={() => null, bound(`${at}.1`)} />
