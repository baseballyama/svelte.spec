<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	import C13 from './C13.svelte';
	onDestroy(() => console.log('teardown 2.2.1.0 0 ' + (document.getElementById('m2.2.1.0') !== null)));
	console.log('init 2.2.1.0 1');
	$effect.pre(() => {
		console.log('init 2.2.1.0 2');
	});
	setContext('c', 4);
	onMount(() => {
		console.log('run 2.2.1.0 4');
		return () => console.log('teardown 2.2.1.0 4 ' + (document.getElementById('m2.2.1.0') !== null));
	});
</script>

<i id="m2.2.1.0"></i>
<C13 />
