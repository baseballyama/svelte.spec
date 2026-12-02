<script>
	import { afterUpdate } from 'svelte';
	let items = [{ n: 0 }];
	let plain = 0;
	function bumpPlain() {
		plain += 1;
	}
	afterUpdate(() => console.log('after', items[0].n));
</script>

{#each items as item}
	<button on:click={() => item.n++}>{item.n}</button>
{/each}
<button on:click={bumpPlain}>plain</button>
