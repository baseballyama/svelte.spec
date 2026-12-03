<script>
	import { hasContext } from 'svelte';
	import C13 from './C13.svelte';
	console.log('had 0.2.0 0 ' + hasContext('a'));
	$effect.pre(() => {
		console.log('init 0.2.0 1');
	});
</script>

<i id="m0.2.0"></i>
<C13 />
