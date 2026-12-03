<script>
	import { getContext, onDestroy, onMount, setContext } from 'svelte';
	export let n;
	const counter = getContext('counter') ?? { next: 0 };
	setContext('counter', counter);
	const i = counter.next++;
	onMount(() => console.log(`${i}:${n}:0`));
	onDestroy(() => console.log(`${i}:${n}:1`));
</script>

{#key n}{#key n}{#each Array(2) as _}a{/each}{/key}{/key}{#if n > 0}r<svelte:self n={n - 1} />{/if}{#if n > 0}{#key n}<svelte:self n={n - 1} />{/key}<i><svelte:self n={n - 2} /></i>{/if}
