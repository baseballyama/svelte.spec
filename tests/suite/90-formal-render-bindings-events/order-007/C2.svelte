<script>
	import { act, att } from './directives.js';
	$effect(() => {
		console.log('i');
		return () => console.log('~i');
	});
</script>


