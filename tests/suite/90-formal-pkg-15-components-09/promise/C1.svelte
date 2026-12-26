<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { slow } from './page.js';

	let { at } = $props();
	onDestroy(() => console.log(`${at}: teardown 0`));
</script>

<b id={at}></b>
<i id="{at}.0" out:slow></i>
