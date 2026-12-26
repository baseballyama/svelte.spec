<svelte:options runes={true} />

<script>
	import { onDestroy, onMount } from 'svelte';
	import { bound } from './page.js';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';

	let { at } = $props();
	let x0 = $state(3);
	onMount(() => {
		console.log(`${at}: callback 1`);
		console.log(`${at}: x0 is ${x0}`);
		return () => console.log(`${at}: teardown 1`);
	});
	onDestroy(() => console.log(`${at}: teardown 2`));
	$effect(() => {
		console.log(`${at}: callback 3`);
		console.log(`${at}: x0 is ${x0}`);
		return () => console.log(`${at}: teardown 3`);
	});
</script>

<b id={at}></b>
<C1 at="{at}.0" bind:this={() => null, bound(`${at}.0`)} />
<i id="{at}.1"></i>
<C3 at="{at}.2" bind:this={() => null, bound(`${at}.2`)} />
