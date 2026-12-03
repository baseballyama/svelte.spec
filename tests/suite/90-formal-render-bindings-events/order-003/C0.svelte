<script>
	import { act, att } from './directives.js';
	$effect(() => {
		console.log('a');
		return () => console.log('~a');
	});
</script>


