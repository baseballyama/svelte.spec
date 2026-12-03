<script>
	import Component from './Component.svelte';
	const arr = Array.from({ length: 2000 });
</script>

{#each arr}
	<Component />
{/each}
<p>done</p>
