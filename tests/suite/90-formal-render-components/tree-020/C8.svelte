<script>
	import { getContext, hasContext, onMount } from 'svelte';
	import C9 from './C9.svelte';
	import C13 from './C13.svelte';
	console.log('got 0.1 0 ' + String(getContext('b')));
	$effect(() => {
		console.log('run 0.1 1');
		return () => console.log('teardown 0.1 1 ' + (document.getElementById('m0.1') !== null));
	});
	console.log('init 0.1 2');
	console.log('had 0.1 3 ' + hasContext('a'));
	onMount(() => {
		console.log('run 0.1 4');
		return () => console.log('teardown 0.1 4 ' + (document.getElementById('m0.1') !== null));
	});
	onMount(() => {
		console.log('run 0.1 5');
		return () => console.log('teardown 0.1 5 ' + (document.getElementById('m0.1') !== null));
	});
</script>

<i id="m0.1"></i>
<C9 />
<C13 />
