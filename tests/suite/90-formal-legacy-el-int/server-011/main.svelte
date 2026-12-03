<script>
	import { beforeUpdate, getContext, onDestroy, onMount, setContext } from 'svelte';
	export let n;
	const counter = getContext('counter') ?? { next: 0 };
	setContext('counter', counter);
	const i = counter.next++;
	onMount(() => console.log(`${i}:${n}:0`));
	beforeUpdate(() => console.log(`${i}:${n}:1`));
	beforeUpdate(() => console.log(`${i}:${n}:2`));
	onDestroy(() => console.log(`${i}:${n}:3`));
</script>

c{#if n > 0}<svelte:self n={n - 2} />{#each Array(1) as _}{#each Array(1) as _}<svelte:self n={n - 2} />{/each}{/each}{/if}{#if n > 0}{#key n}<svelte:self n={n - 1} />{/key}<i><svelte:self n={n - 2} /></i>{/if}
