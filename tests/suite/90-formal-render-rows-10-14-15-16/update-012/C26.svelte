<script>
	import { getContext, onMount } from 'svelte';
	import C27 from './C27.svelte';
	console.log('got 1.0.1.0 0 ' + String(getContext('b')));
	console.log('got 1.0.1.0 1 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 1.0.1.0 2');
	});
	console.log('init 1.0.1.0 3');
</script>

<i id="m1.0.1.0"></i>
<C27 />
