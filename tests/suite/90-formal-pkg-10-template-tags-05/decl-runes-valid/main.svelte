<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

{#if y}{const a = $state(0)}{/if}
{#if y}{const a = $state.raw(0)}{/if}
{#if y}{const a = $derived(1)}{/if}
{#if y}{const a = $derived.by(() => 1)}{/if}
{#if y}{const a = $state.snapshot(o)}{/if}
{#if y}{const a = $state.eager(y)}{/if}
{#if y}{const a = $effect.tracking()}{/if}
{#if y}{const a = $effect.pending()}{/if}
{#if y}{const a = $effect.root(() => {})}{/if}
{#if y}{const a = $inspect(y)}{/if}
{#if y}{const a = $inspect(y).with(() => {})}{/if}
{#if y}{const a = class { a = $state(0); constructor() { this.b = $derived(1); } }}{/if}
{#if y}{const a = () => { let z = $state(0); return () => z; }}{/if}
{#if y}{const a = () => { $effect(() => {}); }}{/if}
{let b = $state(0), c = $derived(b + 1)}{c}
