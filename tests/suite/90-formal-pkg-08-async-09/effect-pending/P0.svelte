<script>
	import { api, api as io } from './api.js';
	import P0_0 from './P0_0.svelte';

	let { r, s } = $props();
</script>

{$effect.pending()}<p title={$effect.pending()}>{($effect.pending() + 1)}</p>{#if $effect.pending()}some{:else}none{/if}<P0_0 x0={$effect.pending()} {r} s={r} /><svelte:boundary>{(await api.load(r, 1))} {$effect.pending()}{api.last((await api.load(r, 1)), $effect.pending())}</svelte:boundary><svelte:boundary>{(await api.load(r, 2))}{$effect.pending()}{#snippet pending()}{$effect.pending()}{/snippet}</svelte:boundary><svelte:boundary>{api.boom($effect.pending())}{#snippet failed(x9)}{x9}{$effect.pending()}{/snippet}</svelte:boundary>
