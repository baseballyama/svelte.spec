<script>
	import Item from './Item.svelte';
	let n = $state(0);
	$effect.pre(() => console.log(`parent: pre ${n}`));
	$effect(() => console.log(`parent: effect ${n}`));
</script>

<button onclick={() => n++}>inc</button>
<ul>
	{#each [1, 2, 3] as index}<Item {index} {n} />{/each}
</ul>
