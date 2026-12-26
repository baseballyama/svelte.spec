<script>
	import { api, api as io } from './api.js';
	import P1_0 from './P1_0.svelte';

	let { x0, r, s } = $props();
	let x1 = 5;
	let x2 = await io.load(s, 0);
	let x3 = 6;
</script>

<p>{x1}</p>{#if x1}<P1_0 x0={x1} {r} s={r} />{/if}<svelte:boundary>{x2}{#snippet pending()}{x1}{/snippet}</svelte:boundary>
