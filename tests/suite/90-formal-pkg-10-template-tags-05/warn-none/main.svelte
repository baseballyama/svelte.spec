<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

{let v = $state.raw(1)}
{v}<p title={v}>{v}</p>
{const a = () => v}{const b = $derived(v)}{const c = $derived.by(() => v)}
{#if y}{const d = v}{d}{/if}<p>{const e = v}{e}</p>{#snippet q()}{const f = v}{f}{/snippet}
{#if y}{let w = $state.raw(1)}{@const g = w}{g}{/if}
{let u = $state(1)}<button onclick={() => u++}>{u}</button>{let h = $state({})}{const i = h}
