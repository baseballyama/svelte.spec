<script>
	import { setContext } from 'svelte';

	$effect(() => {
		setContext('a', 1);
	});
</script>
