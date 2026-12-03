<script>
	import { act, att } from './directives.js';
	$effect(() => {
		console.log('g');
		return () => console.log('~g');
	});
</script>


