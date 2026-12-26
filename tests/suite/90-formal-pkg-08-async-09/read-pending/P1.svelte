<script>
	import { api, api as io } from './api.js';
	import P1_0 from './P1_0.svelte';

	let { x0, r, s } = $props();
	let x1 = 2;
</script>

<svelte:boundary><P1_0 x0={(await api.load(r, 0))} {r} s={r} />{api.say(r, 1)}{api.boom('never')}{#snippet pending()}<p>{(x0 + x1)}</p>{/snippet}</svelte:boundary>{#each [1, 2] as x2}<svelte:boundary>{#if (await api.load(r, 2))}{/if}{#snippet pending()}{x2}{/snippet}</svelte:boundary>{/each}<svelte:boundary>{(await api.load(r, 0))}{#snippet pending()}P3{/snippet}{#snippet failed(x9)}F:{x9}{/snippet}</svelte:boundary>
