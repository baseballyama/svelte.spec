<script>
	import { act, att } from './directives.js';
	$effect(() => {
		console.log('k');
		return () => console.log('~k');
	});
</script>


