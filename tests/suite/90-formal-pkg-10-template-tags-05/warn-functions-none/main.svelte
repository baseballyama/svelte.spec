<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

{let v = $state.raw(1)}
{const n0 = function () { return v; }}
{const n1 = class { m1() { return v; } }}
{const n2 = $derived([1, () => v])}
{const n3 = $inspect(v)}
{const n4 = $effect.root(() => v)}
{#if y}{@const n5 = $inspect(v)}{/if}
{#if y}{@const n6 = () => v}{/if}
{#if y}{@const { n7 = v } = {}}{/if}
{#if y}{@const { [v]: n8 } = {}}{/if}
{#each [1] as { a = v }}{a}{/each}
{#each [1] as i (v)}{i}{/each}
{#if y}{let v = $state.raw(1)}{@const g = () => v}{@const h = () => () => v}<button onclick={() => v}>x</button>{/if}
