<script>
	import { run } from './trace.svelte.js';

	$effect(() => {
		run('effect', [["track"],["owner"],["der",0]]);
	});
</script>


