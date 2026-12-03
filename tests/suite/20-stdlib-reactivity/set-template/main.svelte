<script>
	import { SvelteSet } from 'svelte/reactivity';

	const set = new SvelteSet([0]);
</script>

<button onclick={() => set.delete(0)}>delete initial</button>
<button onclick={() => set.add(set.size + 1)}>add</button>
<button onclick={() => set.delete(set.size)}>delete</button>
<button onclick={() => set.clear()}>clear</button>

<output><p>{set.size}</p>{#each set as item}<div>{item}</div>{/each}{#if set.has(2)}<span>has 2</span>{/if}</output>
