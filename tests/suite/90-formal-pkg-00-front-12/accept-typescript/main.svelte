<script module lang="ts">
	export type T = { a: number };
	export interface I { b: string }
</script>
<script lang="ts">
	let { a, f }: { a: number; f?: (x: T) => void } = $props();
	let s = $state<number>(0);
	declare const z: number;
	function g<X>(this: void, x: X, y?: number): X { return x as X; }
	s = g(1)!;
</script>

{#snippet sn<X extends T>(x: X)}{x.a}{/snippet}{@render sn({ a } satisfies T)}{#each [1] as n: number}{n as any}{/each}
