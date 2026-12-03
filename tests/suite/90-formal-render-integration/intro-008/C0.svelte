<script>
	import { act, att } from './directives.js';
	$effect.pre(() => console.log('p24'));
	$effect(() => {
		console.log('f25');
		return () => console.log('~f25');
	});
	const cls = 'c';
	const refs = {};
</script>

<div>
	<section></section>
</div>
