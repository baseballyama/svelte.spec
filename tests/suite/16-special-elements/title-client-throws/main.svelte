<script>
	import Child from './Child.svelte';
	document.title = 'before';
	let n = $state(0);
	function title() {
		if (n === 0) throw new Error('oops');
		return n;
	}
</script>

<button onclick={() => (n = 0)}>zero</button>
<button onclick={() => (n = 1)}>one</button>
<svelte:boundary>
	<Child {title} />
	{#snippet failed(error, reset)}<button onclick={reset}>{error.message}</button>{/snippet}
</svelte:boundary>
