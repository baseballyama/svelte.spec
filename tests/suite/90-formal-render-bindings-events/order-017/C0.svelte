<script>
	import { act, att } from './directives.js';
	$effect(() => {
		console.log('e');
		return () => console.log('~e');
	});
</script>

<div use:act={'c'} {@attach att('d')}>
	<div {@attach att('a')} use:act={'b'}></div>
</div>
