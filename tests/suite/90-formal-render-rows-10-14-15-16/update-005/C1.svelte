<script>
	import { getContext, hasContext, onMount } from 'svelte';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	onMount(() => {
		console.log('run 0.0 0');
		return () => console.log('teardown 0.0 0 ' + (document.getElementById('m0.0') !== null));
	});
	$effect.pre(() => {
		console.log('init 0.0 1');
	});
	console.log('init 0.0 2');
	console.log('had 0.0 3 ' + hasContext('a'));
	console.log('got 0.0 4 ' + String(getContext('c')));
	$effect(() => {
		console.log('run 0.0 5');
		return () => console.log('teardown 0.0 5 ' + (document.getElementById('m0.0') !== null));
	});
</script>

<i id="m0.0"></i>
<C2 />
<C4 />
