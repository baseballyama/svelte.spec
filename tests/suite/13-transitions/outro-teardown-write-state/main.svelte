<script>
	import Child from './Child.svelte';

	function t(node) {
		return { duration: 100 };
	}

	let show = $state(true);
	let count = $state(0);
</script>

<button onclick={() => (show = false)}>hide</button>
<output>{count}</output>

{#if show}
	<div out:t>
		<Child cleanup={() => count++} />
	</div>
{/if}
