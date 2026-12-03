<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	import C29 from './C29.svelte';
	setContext('b', 4);
	onDestroy(() => console.log('teardown 1.1.0 1 ' + (document.getElementById('m1.1.0') !== null)));
	onMount(() => {
		console.log('run 1.1.0 2');
	});
	$effect.pre(() => {
		console.log('init 1.1.0 3');
	});
</script>

<i id="m1.1.0"></i>
<C29 />
