<script>
	import C from './C.svelte';
	let o = { s: 1 }, call = 's', y = 1, z = 2;
</script>

{#snippet q0()}x{/snippet}
{#snippet q1(a)}x{/snippet}
{#snippet q2({ a, ...b })}x{/snippet}
{#snippet q3([a, ...b])}x{/snippet}
{#snippet q4(a, { b: [...c] })}x{/snippet}
{#snippet q5(a = [...o])}x{/snippet}
