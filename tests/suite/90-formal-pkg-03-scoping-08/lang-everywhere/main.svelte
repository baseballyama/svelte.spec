<script module lang="ts">
	export type A = { v: number };
</script>

<script lang="ts">
	let items: A[] = [{ v: 1 }];
</script>

{#each items as { v }: A, i (i as number)}<p title={v as any}>{(v as number)!}</p>{/each}
{#await items then [x]: A[]}{x.v}{/await}
{#snippet s<T>(x: T, y?: A)}{@const z: T = x}{z}{y}{/snippet}
{@render s<number>(1 satisfies number)}