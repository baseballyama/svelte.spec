<script>
	import { getContext, onDestroy, onMount, setContext } from 'svelte';
	export let n;
	const counter = getContext('counter') ?? { next: 0 };
	setContext('counter', counter);
	const i = counter.next++;
	onDestroy(() => console.log(`${i}:${n}:0`));
	onMount(() => console.log(`${i}:${n}:1`));
</script>

b{#if n > 0}r<svelte:self n={n - 1} />{/if}
