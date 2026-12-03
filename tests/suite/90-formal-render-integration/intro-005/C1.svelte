<script>
	import { act, att } from './directives.js';
	$effect.pre(() => console.log('p14'));
	$effect(() => {
		console.log('f15');
		return () => console.log('~f15');
	});
	const cls = 'c';
	const refs = {};
</script>

