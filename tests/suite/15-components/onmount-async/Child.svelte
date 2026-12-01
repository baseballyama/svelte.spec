<script>
	import { onMount } from 'svelte';
	onMount(async () => {
		console.log('mount');
		return () => console.log('never called');
	});
</script>

<p>child</p>
