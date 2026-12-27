<script>
	import T0 from './T0.svelte';
	import T1 from './T1.svelte';
	import T2 from './T2.svelte';
</script>

{#each [T0, T1, T2] as T}
	<li><svelte:boundary><T />{#snippet failed(e)}<b>{e.name}</b>{/snippet}</svelte:boundary></li>
{/each}
