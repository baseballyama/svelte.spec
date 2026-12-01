<svelte:options customElement="ce-t-no-flush" />

<script>
	import { onMount } from 'svelte';

	console.log('init');
	onMount(() => console.log('mount'));
	$effect(() => console.log('effect'));
</script>

<p>content</p>
