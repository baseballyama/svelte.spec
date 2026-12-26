<svelte:options runes={true} />

<script>
	import { onDestroy, onMount } from 'svelte';

	let { at } = $props();
	onMount(() => {
		console.log(`${at}: callback 0`);
		return () => console.log(`${at}: teardown 0`);
	});
	onDestroy(() => console.log(`${at}: teardown 1`));
</script>

<b id={at}></b>
<i id="{at}.0"></i>
