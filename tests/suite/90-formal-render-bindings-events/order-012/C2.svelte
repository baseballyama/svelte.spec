<script>
	import { act, att } from './directives.js';
	import C1 from './C1.svelte';
	$effect(() => {
		console.log('c');
		return () => console.log('~c');
	});
</script>

<C1 />
