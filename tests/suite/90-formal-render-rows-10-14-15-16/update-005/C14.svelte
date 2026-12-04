<script>
	import { hasContext } from 'svelte';
	import C15 from './C15.svelte';
	$effect.pre(() => {
		console.log('init 1 0');
	});
	console.log('had 1 1 ' + hasContext('a'));
	console.log('had 1 2 ' + hasContext('a'));
</script>

<i id="m1"></i>
<C15 />
