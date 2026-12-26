<script>
	import { writable } from 'svelte/store';
	const items = writable([{ n: 1 }]);
</script>

{#each $items as item}
	<button
		onclick={() => {
			console.log((item.n = 5));
			console.log((item.n += 2));
			console.log(item.n++);
			console.log(++item.n);
		}}>{item.n}</button>
{/each}
