<script>
	import { getContext, hasContext, onMount } from 'svelte';
	import C11 from './C11.svelte';
	console.log('had 1.0.0.0 0 ' + hasContext('a'));
	onMount(() => {
		console.log('run 1.0.0.0 1');
		return () => console.log('teardown 1.0.0.0 1 ' + (document.getElementById('m1.0.0.0') !== null));
	});
	console.log('init 1.0.0.0 2');
	console.log('got 1.0.0.0 3 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 1.0.0.0 4');
		return () => console.log('teardown 1.0.0.0 4 ' + (document.getElementById('m1.0.0.0') !== null));
	});
</script>

<i id="m1.0.0.0"></i>
<C11 />
