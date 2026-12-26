<svelte:options runes={true} />

<script>
	import { onMount } from 'svelte';
	import { slow } from './page.js';

	let { at, p0: x1 } = $props();
	let x0 = $state(1);
	$effect(() => {
		console.log(`${at}: callback 2`);
		console.log(`${at}: x1 is ${x1}`);
		return () => console.log(`${at}: teardown 2`);
	});
	onMount(() => {
		console.log(`${at}: callback 3`);
		console.log(`${at}: x0 is ${x0}`);
		return () => console.log(`${at}: teardown 3`);
	});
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
<i id="{at}.0" out:slow></i>
