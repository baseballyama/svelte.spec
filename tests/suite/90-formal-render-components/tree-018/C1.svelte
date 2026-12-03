<script>
	import { onDestroy, setContext } from 'svelte';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	onDestroy(() => console.log('teardown 0.0 0 ' + (document.getElementById('m0.0') !== null)));
	setContext('a', 5);
	setContext('b', 7);
	$effect(() => {
		console.log('run 0.0 3');
		return () => console.log('teardown 0.0 3 ' + (document.getElementById('m0.0') !== null));
	});
</script>

<i id="m0.0"></i>
<C2 />
<C4 />
