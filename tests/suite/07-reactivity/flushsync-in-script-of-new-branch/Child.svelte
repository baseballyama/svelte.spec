<script>
	import { flushSync } from 'svelte';

	$effect.pre(() => {
		$effect(() => {
			console.log('inner');
		});
	});
	flushSync();
</script>
