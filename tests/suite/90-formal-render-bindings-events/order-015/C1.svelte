<script>
	import { act, att } from './directives.js';
	import C0 from './C0.svelte';
	$effect(() => {
		console.log('j');
		return () => console.log('~j');
	});
</script>

<C0 />
