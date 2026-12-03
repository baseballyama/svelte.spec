<script>
	import { getContext, setContext } from 'svelte';
	import C10 from './C10.svelte';
	$effect.pre(() => {
		console.log('init 1.1.0.0 0');
	});
	$effect(() => {
		console.log('run 1.1.0.0 1');
		return () => console.log('teardown 1.1.0.0 1 ' + (document.getElementById('m1.1.0.0') !== null));
	});
	setContext('a', 8);
	console.log('got 1.1.0.0 3 ' + String(getContext('b')));
</script>

<i id="m1.1.0.0"></i>
<C10 />
