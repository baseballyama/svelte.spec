<script>
	import { hasContext, onMount } from 'svelte';
	import C29 from './C29.svelte';
	import C30 from './C30.svelte';
	console.log('had 2.1.0.1 0 ' + hasContext('a'));
	console.log('had 2.1.0.1 1 ' + hasContext('a'));
	console.log('init 2.1.0.1 2');
	$effect.pre(() => {
		console.log('init 2.1.0.1 3');
	});
	onMount(() => {
		console.log('run 2.1.0.1 4');
		return () => console.log('teardown 2.1.0.1 4 ' + (document.getElementById('m2.1.0.1') !== null));
	});
</script>

<i id="m2.1.0.1"></i>
<C29 />
<C30 />
