<script>
	import { hasContext, onMount } from 'svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	console.log('had 0.0.1 0 ' + hasContext('a'));
	onMount(() => {
		console.log('run 0.0.1 1');
	});
	onMount(() => {
		console.log('run 0.0.1 2');
	});
	$effect(() => {
		console.log('run 0.0.1 3');
		return () => console.log('teardown 0.0.1 3 ' + (document.getElementById('m0.0.1') !== null));
	});
	onMount(() => {
		console.log('run 0.0.1 4');
		return () => console.log('teardown 0.0.1 4 ' + (document.getElementById('m0.0.1') !== null));
	});
</script>

<i id="m0.0.1"></i>
<C5 />
<C6 />
