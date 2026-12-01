<script>
	import Child from './Child.svelte';

	let show = $state(true);
	let value = $state(0);

	function t(node) {
		return { duration: 100 };
	}
</script>

<button onclick={() => (show = false)}>hide</button>
<button onclick={() => (value = 1)}>change</button>

{#if show}
	<div out:t><Child read={() => [show, value]} /></div>
{/if}
