<script>
	import { hasContext, onDestroy, onMount, setContext } from 'svelte';
	import C4 from './C4.svelte';
	console.log('had 1.0 0 ' + hasContext('a'));
	onDestroy(() => console.log('teardown 1.0 1 ' + (document.getElementById('m1.0') !== null)));
	setContext('b', 4);
	onMount(() => {
		console.log('run 1.0 3');
		return () => console.log('teardown 1.0 3 ' + (document.getElementById('m1.0') !== null));
	});
	onDestroy(() => console.log('teardown 1.0 4 ' + (document.getElementById('m1.0') !== null)));
</script>

<i id="m1.0"></i>
<C4 />
