<script>
	import Child from './Child.svelte';
	import * as all from 'svelte';
	function g() {}
	class A {}
	let v = $state('a'), w = $state('b');
	let el = $state(), f = (x) => x;
	let o = $state({ a: 'a', b: { c: 'c' } });
	const k = { a: 'a' };
</script>

<input bind:value={k.a} />
<input bind:value={all.x} />
{#each [o] as item, i}<input bind:value={item.a} /><input bind:value={i.x} />{/each}
{#snippet s(p)}<input bind:value={p.a} />{#each p as p}<input bind:value={p.b} />{/each}{/snippet}
<Child bind:x={g} bind:y={A} />
<input bind:value={() => k, () => all} />
