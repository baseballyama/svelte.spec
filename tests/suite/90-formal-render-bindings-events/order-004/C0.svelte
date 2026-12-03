<script>
	import { act, att } from './directives.js';
	$effect(() => {
		console.log('c');
		return () => console.log('~c');
	});
</script>


