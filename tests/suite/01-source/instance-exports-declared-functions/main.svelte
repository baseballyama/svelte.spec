<script>
	import Sub from './Sub.svelte';
	let sub = $state();
</script>

<Sub bind:this={sub} />
<button onclick={() => sub.increment()}>Increment</button>
<button onclick={() => sub.decrement()}>Decrement</button>
<button onclick={() => sub.double()}>Double</button>
