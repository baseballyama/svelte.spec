<script>
	import { beforeUpdate, afterUpdate, onMount } from 'svelte';
	let n = 0;
	$: console.log('reactive', n);
	beforeUpdate(() => console.log('before', n));
	onMount(() => console.log('mount'));
	afterUpdate(() => console.log('after', n));
</script>

<button on:click={() => n++}>{n}</button>
