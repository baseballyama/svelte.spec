<script>
	import { act, att } from './directives.js';
	$effect(() => {
		console.log('f');
		return () => console.log('~f');
	});
</script>

<div use:act={'d'} {@attach att('e')}>
	<div {@attach att('c')}></div>
</div>
