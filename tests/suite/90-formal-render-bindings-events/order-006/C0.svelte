<script>
	import { act, att } from './directives.js';
	$effect(() => {
		console.log('g');
		return () => console.log('~g');
	});
</script>

<svelte:element this={'div'} {@attach att('c')} use:act={'d'}></svelte:element>
<div use:act={'e'} {@attach att('f')}></div>
