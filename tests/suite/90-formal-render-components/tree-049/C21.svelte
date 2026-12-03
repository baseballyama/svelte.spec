<script>
	import { hasContext, onMount } from 'svelte';
	import C22 from './C22.svelte';
	import C23 from './C23.svelte';
	console.log('had 2.0 0 ' + hasContext('b'));
	onMount(() => {
		console.log('run 2.0 1');
	});
	console.log('init 2.0 2');
	$effect(() => {
		console.log('run 2.0 3');
		return () => console.log('teardown 2.0 3 ' + (document.getElementById('m2.0') !== null));
	});
</script>

<i id="m2.0"></i>
<C22 />
<C23 />
