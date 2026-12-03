<script>
	import { setContext } from 'svelte';
	import C4 from './C4.svelte';
	setContext('a', 5);
	$effect(() => {
		console.log('run 1.0.0.0 1');
		return () => console.log('teardown 1.0.0.0 1 ' + (document.getElementById('m1.0.0.0') !== null));
	});
	setContext('c', 3);
	$effect(() => {
		console.log('run 1.0.0.0 3');
	});
	$effect(() => {
		console.log('run 1.0.0.0 4');
		return () => console.log('teardown 1.0.0.0 4 ' + (document.getElementById('m1.0.0.0') !== null));
	});
</script>

<i id="m1.0.0.0"></i>
<C4 />
