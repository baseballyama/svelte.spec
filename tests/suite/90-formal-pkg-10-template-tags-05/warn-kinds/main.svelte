<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

{const a = $derived(1), b = a}
{const c = $derived.by(() => 1)}{const d = c}
{let e = $state(1)}{const f = e}
{let g = $state({})}{const h = g}<button onclick={() => (g = {})}>x</button>
{#if y}{const { i } = $derived(o)}{const j = i}{/if}
