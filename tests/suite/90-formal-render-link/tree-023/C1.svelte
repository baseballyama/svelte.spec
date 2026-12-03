<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	import C2 from './C2.svelte';
	setContext('b', 7);
	onMount(() => {
		console.log('run 0.0 1');
	});
	onMount(() => {
		console.log('run 0.0 2');
	});
	onDestroy(() => console.log('teardown 0.0 3 ' + (document.getElementById('m0.0') !== null)));
</script>

<i id="m0.0"></i>
<C2 />
