<script>
	import { hasContext } from 'svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	console.log('init 0.0.0 0');
	console.log('had 0.0.0 1 ' + hasContext('c'));
	console.log('init 0.0.0 2');
	$effect(() => {
		console.log('run 0.0.0 3');
		return () => console.log('teardown 0.0.0 3 ' + (document.getElementById('m0.0.0') !== null));
	});
</script>

<i id="m0.0.0"></i>
<C3 />
<C4 />
