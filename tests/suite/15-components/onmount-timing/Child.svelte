<script>
	import { onMount } from 'svelte';
	let { name } = $props();
	let el;
	console.log(`${name} script`);
	onMount(() => console.log(`${name} mount`, el.isConnected, document.body.contains(el)));
</script>

<p bind:this={el}>{name}</p>
