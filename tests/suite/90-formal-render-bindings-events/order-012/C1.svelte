<script>
	import { act, att } from './directives.js';
	import C0 from './C0.svelte';
	$effect(() => {
		console.log('b');
		return () => console.log('~b');
	});
</script>

<C0 />
