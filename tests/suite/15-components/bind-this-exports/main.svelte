<script>
	import { onMount } from 'svelte';
	import Counter from './Counter.svelte';

	let counter = $state();
	console.log('script', counter);
	onMount(() => console.log('onMount', counter.label, typeof counter.increment));
	$effect(() => console.log('effect', counter.count));
</script>

<Counter bind:this={counter} />
<button onclick={() => counter.increment()}>inc</button>
<button onclick={() => (counter.count = 10)}>set</button>
