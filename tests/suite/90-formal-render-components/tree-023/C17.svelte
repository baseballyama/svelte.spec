<script>
	import { getContext, hasContext, onDestroy } from 'svelte';
	import C18 from './C18.svelte';
	console.log('got 1.0 0 ' + String(getContext('b')));
	$effect(() => {
		console.log('run 1.0 1');
		return () => console.log('teardown 1.0 1 ' + (document.getElementById('m1.0') !== null));
	});
	console.log('got 1.0 2 ' + String(getContext('b')));
	console.log('had 1.0 3 ' + hasContext('a'));
	console.log('init 1.0 4');
	onDestroy(() => console.log('teardown 1.0 5 ' + (document.getElementById('m1.0') !== null)));
</script>

<i id="m1.0"></i>
<C18 />
