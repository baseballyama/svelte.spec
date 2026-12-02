<script>
	import './Inner.svelte';

	let count = $state(1);
</script>

<button onclick={() => count++}>inc</button>
<ce-t-set-during-flush value={count}></ce-t-set-during-flush>
{#each [count] as row}<span>{row}</span>{/each}
