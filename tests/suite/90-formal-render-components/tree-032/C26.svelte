<script>
	import { getContext, onMount } from 'svelte';
	import C27 from './C27.svelte';
	console.log('got 2.0 0 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 2.0 1');
		return () => console.log('teardown 2.0 1 ' + (document.getElementById('m2.0') !== null));
	});
</script>

<i id="m2.0"></i>
<C27 />
