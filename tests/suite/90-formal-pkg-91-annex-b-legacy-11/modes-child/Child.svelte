<svelte:options runes={true} />

<script>
	import Leaf from './Leaf.svelte';
	let n = $state(1);
</script>

<p><slot v={n}>fallback {n}</slot></p>{#each [1, 2] as i}<slot name="y" w={n + i} />{/each}<Leaf><slot name="x" slot="z">fx</slot></Leaf><button onclick={() => { n += 1 }}>n</button>
