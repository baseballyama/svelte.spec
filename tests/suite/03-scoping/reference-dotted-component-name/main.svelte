<script>
	import A from './A.svelte';
	import B from './B.svelte';
	const o = { C: A };
</script>

<o.C />
{#each [{ C: B }] as o}
	<o.C />
{/each}
{#snippet s(o)}
	<o.C />
{/snippet}
{@render s({ C: B })}
