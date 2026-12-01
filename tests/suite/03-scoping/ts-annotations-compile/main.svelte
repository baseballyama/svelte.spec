<script lang="ts" generics="T extends string">
	interface Item {
		id: number;
	}
	type Id = Item['id'];
	let { label }: { label?: T } = $props();
	let items: Item[] = $state([{ id: 1 }]);
	let x!: number;
	function id<U>(value: U): U {
		return value;
	}
	function isNumber(v: unknown): v is number {
		return typeof v === 'number';
	}
	const n = id<number>(1) as Id;
	const m = (items[0]!.id satisfies number) + <number>n;
	const f = id<string>;
</script>

{#each items as item: Item (item.id)}
	{@const doubled: number = item.id * 2}
	<p>{doubled as number}{label!}{f('a')}{m}{x}{isNumber(1)}</p>
{/each}

{#snippet row<V>(value: V, { a }: { a: number })}
	<p>{value}{a}</p>
{/snippet}
{@render row<number>(1, { a: 2 })}
<button onclick={(e: MouseEvent) => console.log(e.button as number)}>x</button>
