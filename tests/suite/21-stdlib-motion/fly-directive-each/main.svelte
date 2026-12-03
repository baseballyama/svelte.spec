<script>
	import { fly } from 'svelte/transition';
	let items = $state([1]);
	const linear = (t) => t;
</script>

<button onclick={() => items.push(items.length + 1)}>add</button>
<button onclick={() => items.shift()}>remove</button>
<ul>
	{#each items as item (item)}
		<li transition:fly={{ x: 100, y: '2em', duration: 120, easing: linear }}>{item}</li>
	{/each}
</ul>
