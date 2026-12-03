<script>
	import { beforeUpdate, getContext, onDestroy, onMount, setContext } from 'svelte';
	export let n;
	const counter = getContext('counter') ?? { next: 0 };
	setContext('counter', counter);
	const i = counter.next++;
	onMount(() => console.log(`${i}:${n}:0`));
	onMount(() => console.log(`${i}:${n}:1`));
	beforeUpdate(() => console.log(`${i}:${n}:2`));
	onDestroy(() => console.log(`${i}:${n}:3`));
	onDestroy(() => console.log(`${i}:${n}:4`));
</script>

<span>{#if n > 1}<span>c{n}</span>{#key n}<svelte:self n={n - 2} />{/key}{/if}</span>{#if n > 0}{#if n > 0}{#key n}{n}a{/key}{:else}{#if n > 0}bc{:else}{n}{/if}{/if}{:else}{#if n > 1}a<svelte:self n={n - 1} />{:else}{#each Array(2) as _}a{/each}{/if}{/if}{#key n}{n}{#if n > 0}b{/if}{/key}{#if n > 0}{#key n}<svelte:self n={n - 1} />{/key}<i><svelte:self n={n - 2} /></i>{/if}
