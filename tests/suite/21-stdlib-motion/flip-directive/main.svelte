<script>
	import { flip } from 'svelte/animate';
	let items = $state([1, 2, 3]);
	const linear = (t) => t;
</script>

<button onclick={() => items.reverse()}>reverse</button>
<ul>
	{#each items as item (item)}
		<li style="transform-origin: 0px 0px" animate:flip={{ duration: 100, easing: linear }}>{item}</li>
	{/each}
</ul>
