<script>
	import Nested from './Nested.svelte';
	let foo = false;
</script>

<button on:click={() => (foo = !foo)}>toggle</button>
<Nested>
	{#if foo}
		<p>conditional</p>
	{/if}
	<p>unconditional</p>
</Nested>
