{#snippet s(a)}{a}{/snippet}
{@render /* svelte-ignore perf_avoid_nested_class */ s(() => {
	class A {}
	return A;
})}
