<script>
	import { onMount } from 'svelte';
	onMount(() => {
		console.log('mount');
		return () => console.log('cleanup');
	});
	onMount(() => 'not a function');
</script>

<p>child</p>
