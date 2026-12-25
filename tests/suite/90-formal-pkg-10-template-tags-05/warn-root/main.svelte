<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

{let v = $state.raw(1)}
{const n0 = v}
{const n1 = [v, v]}
{let n2 = $state(v)}
{let n3 = $state.snapshot(v)}
{let n4 = $derived.by(v)}
{const { n5 = v } = {}}
{#if y}{@const n0 = v}{n0}{/if}
{#each [1] as i}<C>{@const n1 = v}{n1}</C>{/each}
{#snippet q()}{@const n2 = v}{n2}{/snippet}
