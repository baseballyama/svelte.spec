<script>
	import { afterUpdate, beforeUpdate, getContext, onDestroy, onMount, setContext } from 'svelte';
	export let n;
	const counter = getContext('counter') ?? { next: 0 };
	setContext('counter', counter);
	const i = counter.next++;
	afterUpdate(() => console.log(`${i}:${n}:0`));
	onMount(() => console.log(`${i}:${n}:1`));
	onDestroy(() => console.log(`${i}:${n}:2`));
	beforeUpdate(() => console.log(`${i}:${n}:3`));
</script>

{#key n}b{#each Array(0) as _}{#if n > 0}<svelte:self n={n - 2} />a{/if}{/each}{/key}{#if n > 0}{#key n}<svelte:self n={n - 1} />{/key}<i><svelte:self n={n - 2} /></i>{/if}
