<script>
	import Child from './Child.svelte';

	function t(node) {
		return { duration: 100 };
	}

	let show = $state(true);
</script>

<button onclick={() => (show = false)}>hide</button>

{#if show}
	<div in:t>
		<Child {show} />
	</div>
{/if}

{#if show}
	<Child {show} />
{/if}
