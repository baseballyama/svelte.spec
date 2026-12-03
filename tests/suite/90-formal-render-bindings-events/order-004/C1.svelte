<script>
	import { act, att } from './directives.js';
	import C0 from './C0.svelte';
	$effect(() => {
		console.log('d');
		return () => console.log('~d');
	});
</script>

<C0 />
<div></div>
