<script>
	import C3 from './C3.svelte';
	let { s } = $props();
</script>

<C3 {s} />
{#each [...s.v2] as k (k)}
	<p title="n12"></p>
{/each}
