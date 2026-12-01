<script>
	import C from './B.svelte';
	import A from './A.svelte';
	const color = 'blue';
</script>

<C />
{#each [A] as C}
	<C />
{/each}
<p style:color>outer</p>
{#each ['red'] as color}
	<p style:color>inner</p>
{/each}
