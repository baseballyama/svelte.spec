<script>
	import './Inner.svelte';

	let count = $state(1);
</script>

<button onclick={() => count++}>inc</button>
<ce-t-flush-each-accessor value={count}></ce-t-flush-each-accessor>
{#each [count] as row}<span>{row}</span>{/each}
