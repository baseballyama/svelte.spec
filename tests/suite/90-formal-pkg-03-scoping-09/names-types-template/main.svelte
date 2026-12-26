<script lang="ts">
	let items: number[] = [1];
	function f<T>(x: T): T {
		return x;
	}
</script>

{#snippet s(a: $a, b?: typeof $b)}{a}{b as $c}{/snippet}
{#each items as item: $Item, i (item as $$Key)}
	{@const n: typeof $count = item}
	<p title={f<typeof $$foo>(n as any)}>{(n satisfies $d)!}{i}</p>
{/each}
{@render s(1 as typeof arguments)}
