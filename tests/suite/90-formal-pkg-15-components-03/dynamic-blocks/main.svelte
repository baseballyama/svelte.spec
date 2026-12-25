<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	let Y = $state(A);
	let Z = $state(B);
	const steps = [
		() => { Y = C; },
		() => { Z = A; Y = B; }
	];
	const next = () => steps.shift()();
</script>

<button onclick={next}>next</button>
{#each [Y, Z] as X}<X />{/each}{#snippet s(X)}<X />{/snippet}{@render s(Y)}{#if true}{@const X = Z}<X />{/if}{#await Y then X}<X />{/await}
