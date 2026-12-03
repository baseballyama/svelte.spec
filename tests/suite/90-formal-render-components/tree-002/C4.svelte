<script>
	import { hasContext, onMount } from 'svelte';
	import C5 from './C5.svelte';
	console.log('had 0.0.1.0 0 ' + hasContext('b'));
	onMount(() => {
		console.log('run 0.0.1.0 1');
	});
	$effect.pre(() => {
		console.log('init 0.0.1.0 2');
	});
	onMount(() => {
		console.log('run 0.0.1.0 3');
		return () => console.log('teardown 0.0.1.0 3 ' + (document.getElementById('m0.0.1.0') !== null));
	});
</script>

<i id="m0.0.1.0"></i>
<C5 />
