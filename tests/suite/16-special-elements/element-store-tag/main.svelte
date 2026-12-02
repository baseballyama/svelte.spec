<script>
	import { writable } from 'svelte/store';
	const tag = writable('div');
	let size = 1;
</script>

<svelte:element this={$tag}>store</svelte:element>
<svelte:element this="{`h${size}`}">h{size}</svelte:element>
<button on:click={() => { tag.set('nav'); size = 2; }}>change</button>
