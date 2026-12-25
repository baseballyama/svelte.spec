<script>
	import Child from './Child.svelte';
	let show = $state(true);
	let n = $state(1);
</script>

<button onclick={() => { n = 2; show = false; }}>both</button>
<button onclick={() => { n = 3; show = true; }}>in</button>
<button onclick={() => (n = 4)}>n</button>
<button onclick={() => (show = false)}>out</button>

{#if show}
	<Child {n} />
{/if}
