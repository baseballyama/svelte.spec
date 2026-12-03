<script>
	import { hasContext } from 'svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	console.log('had 0.1.1.0 0 ' + hasContext('c'));
	$effect(() => {
		console.log('run 0.1.1.0 1');
	});
	console.log('init 0.1.1.0 2');
	$effect.pre(() => {
		console.log('init 0.1.1.0 3');
	});
	$effect(() => {
		console.log('run 0.1.1.0 4');
		return () => console.log('teardown 0.1.1.0 4 ' + (document.getElementById('m0.1.1.0') !== null));
	});
</script>

<i id="m0.1.1.0"></i>
<C7 />
<C8 />
