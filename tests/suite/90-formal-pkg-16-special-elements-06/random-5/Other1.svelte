<script>
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C5 from './C5.svelte';
	let { s } = $props();
</script>

{#each [...s.v2] as k (k)}
	<C1 {s} {k} />
{/each}
{#key s.v4}
	<C2 {s} />
	{#each [...s.v3] as k (k)}
		<p title="n37"></p>
		<p title="n38"></p>
	{/each}
{/key}
<svelte:head>
	<C3 {s} />
	<C5 {s} />
</svelte:head>
