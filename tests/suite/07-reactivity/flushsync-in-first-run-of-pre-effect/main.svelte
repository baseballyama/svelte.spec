<script>
	import { flushSync } from 'svelte';
	$effect(() => {
		$effect.pre(() => {
			$effect(() => {
				console.log('inner');
			});
			flushSync();
		});
	});
</script>
