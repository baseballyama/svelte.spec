<script>
	import { beforeUpdate, afterUpdate, onMount } from 'svelte';
	let count = 0;
	const text = () => document.querySelector('#out')?.textContent ?? null;
	beforeUpdate(() => console.log('before', count, text()));
	afterUpdate(() => console.log('after', count, text()));
	onMount(() => console.log('mount'));
	console.log('init');
</script>

<button on:click={() => count++}>inc</button>
<p id="out">{count}</p>
