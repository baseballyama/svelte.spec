<svelte:options runes={true} />

<script>
	import { onDestroy, onMount } from 'svelte';
	import { bound } from './page.js';
	import C2 from './C2.svelte';

	let { at } = $props();
	onMount(() => {
		console.log(`${at}: callback 0`);
		return () => console.log(`${at}: teardown 0`);
	});
	onDestroy(() => console.log(`${at}: teardown 1`));
</script>

<b id={at}></b>
<C2 at="{at}.0" bind:this={() => null, bound(`${at}.0`)} />
