<script>
	import { afterUpdate, getContext, onDestroy, setContext } from 'svelte';
	export let n;
	const counter = getContext('counter') ?? { next: 0 };
	setContext('counter', counter);
	const i = counter.next++;
	afterUpdate(() => console.log(`${i}:${n}:0`));
	onDestroy(() => console.log(`${i}:${n}:1`));
</script>

b{#if n > 1}{#each Array(2) as _}{#if n > 1}a{/if}{/each}{/if}{#if n > 0}r<svelte:self n={n - 1} />{/if}
