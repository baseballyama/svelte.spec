<script>
	import { act, att } from './directives.js';
	import C0 from './C0.svelte';
	$effect(() => {
		console.log('h');
		return () => console.log('~h');
	});
</script>

<div {@attach att('f')}></div>
<C0 />
