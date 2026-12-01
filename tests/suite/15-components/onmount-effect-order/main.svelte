<script>
	import { onMount } from 'svelte';
	$effect(() => console.log('effect 1'));
	onMount(() => console.log('mount 1'));
	$effect(() => console.log('effect 2'));
	onMount(() => console.log('mount 2'));
</script>
