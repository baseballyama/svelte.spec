<script>
	import { hasContext, setContext } from 'svelte';
	import C4 from './C4.svelte';
	console.log('had 2.0 0 ' + hasContext('c'));
	$effect.pre(() => {
		console.log('init 2.0 1');
	});
	setContext('b', 5);
</script>

<i id="m2.0"></i>
<C4 />
