<script>
	import { beforeUpdate, getContext, onDestroy, setContext } from 'svelte';
	export let n;
	const counter = getContext('counter') ?? { next: 0 };
	setContext('counter', counter);
	const i = counter.next++;
	beforeUpdate(() => console.log(`${i}:${n}:0`));
	onDestroy(() => console.log(`${i}:${n}:1`));
	onDestroy(() => console.log(`${i}:${n}:2`));
</script>

{n}a{#if n > 1}<svelte:self n={n - 1} />{:else}{#if n > 1}{n}{#if n > 0}c{:else}{n}{/if}{/if}{/if}
