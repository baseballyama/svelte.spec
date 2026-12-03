<script lang="ts">
	import { flip } from 'svelte/animate';
	let items = $state([1, 2]);
	const linear = (t: number) => t;
</script>

<button onclick={() => items.reverse()}>reverse</button>
<ul>
	{#each items as item (item)}
		<li style="transform-origin: 0px 0px; transform: rotate(10deg)" animate:flip={{ duration: 120, easing: linear }}>{item}</li>
	{/each}
</ul>
