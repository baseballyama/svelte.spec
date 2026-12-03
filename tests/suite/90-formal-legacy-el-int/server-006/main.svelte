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
</script>

{#if n > 1}{n}{:else}{#key n}<b>bb</b>{/key}{/if}c{#if n > 0}r<svelte:self n={n - 1} />{/if}
