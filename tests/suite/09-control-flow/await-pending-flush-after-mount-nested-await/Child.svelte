<script>
	import { onMount } from 'svelte';

	onMount(() => console.log('mount'));
	$effect(() => console.log('effect'));
</script>

<p>child</p>
