<script>
	import { beforeUpdate, getContext, onDestroy, onMount, setContext } from 'svelte';
	export let n;
	const counter = getContext('counter') ?? { next: 0 };
	setContext('counter', counter);
	const i = counter.next++;
	onMount(() => console.log(`${i}:${n}:0`));
	beforeUpdate(() => console.log(`${i}:${n}:1`));
	onMount(() => console.log(`${i}:${n}:2`));
	onMount(() => console.log(`${i}:${n}:3`));
	onDestroy(() => console.log(`${i}:${n}:4`));
</script>

{#key n}{#if n > 1}<svelte:self n={n - 2} />{:else}{#if n > 1}{n}{/if}{/if}{/key}{#if n > 0}{#key n}<svelte:self n={n - 1} />{/key}<i><svelte:self n={n - 2} /></i>{/if}
