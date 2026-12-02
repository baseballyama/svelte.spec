<script>
	import Child from './Child.svelte';

	let count = $state(0);
	let aborted = $state(0);
</script>

<p>{aborted}</p>
<button onclick={() => count++}>increment</button>

{#if count % 2 === 0}
	<Child {count} bind:aborted />
{/if}
