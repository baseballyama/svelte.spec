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

<span>{#if n > 0}b{#each Array(1) as _}c{/each}{/if}<i>{#each Array(0) as _}{n}{/each}{#each Array(0) as _}{n}{/each}</i></span>{#key n}ab{/key}{#key n}{#if n > 1}<svelte:self n={n - 1} /><svelte:self n={n - 2} />{/if}{#if n > 1}<span>b</span>b{:else}{#key n}cb{/key}{/if}{/key}
