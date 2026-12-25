<script>
	import Field from './Field.svelte';

	let xs = $state(['a', 0, null, '']);
</script>

{#each xs as x}<Field value={x} />{:else}{/each}
