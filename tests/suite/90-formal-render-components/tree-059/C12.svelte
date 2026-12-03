<script>
	import { onMount, setContext } from 'svelte';
	import C13 from './C13.svelte';
	onMount(() => {
		console.log('run 1 0');
		return () => console.log('teardown 1 0 ' + (document.getElementById('m1') !== null));
	});
	console.log('init 1 1');
	setContext('b', 5);
	console.log('init 1 3');
</script>

<i id="m1"></i>
<C13 />
