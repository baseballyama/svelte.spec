<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	let Y = A;
	const steps = [
		() => { Y = B; }
	];
	const next = () => steps.shift()();
</script>

<button onclick={next}>next</button>
{#each [Y] as X}<X />{/each}{#snippet s(X)}<X />{/snippet}{@render s(Y)}{#if true}{@const X = Y}<X />{/if}
