<script>
	import { getContext, setContext } from 'svelte';
	import C2 from './C2.svelte';
	setContext('b', 2);
	$effect.pre(() => {
		console.log('init 0 1');
	});
	console.log('got 0 2 ' + String(getContext('b')));
	$effect(() => {
		console.log('run 0 3');
		return () => console.log('teardown 0 3 ' + (document.getElementById('m0') !== null));
	});
</script>

<i id="m0"></i>
<C2 />
