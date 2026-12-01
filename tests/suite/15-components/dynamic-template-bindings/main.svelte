<script>
	import A from './A.svelte';
	import B from './B.svelte';
	let flag = $state(true);
</script>

{#snippet render(C)}<C />{/snippet}

<button onclick={() => (flag = false)}>swap</button>
{#if true}
	{@const Picked = flag ? A : B}
	<Picked />
{/if}
{@render render(flag ? A : B)}
