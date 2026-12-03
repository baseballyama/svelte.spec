<script>
	import { getContext, onMount } from 'svelte';
	import C7 from './C7.svelte';
	console.log('init 1.0.0.1 0');
	console.log('got 1.0.0.1 1 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 1.0.0.1 2');
		return () => console.log('teardown 1.0.0.1 2 ' + (document.getElementById('m1.0.0.1') !== null));
	});
</script>

<i id="m1.0.0.1"></i>
<C7 />
