<script>
	import { getContext, hasContext, onDestroy, onMount } from 'svelte';
	import C9 from './C9.svelte';
	onMount(() => {
		console.log('run 1.0.0 0');
	});
	console.log('had 1.0.0 1 ' + hasContext('b'));
	console.log('had 1.0.0 2 ' + hasContext('b'));
	console.log('got 1.0.0 3 ' + String(getContext('c')));
	onDestroy(() => console.log('teardown 1.0.0 4 ' + (document.getElementById('m1.0.0') !== null)));
</script>

<i id="m1.0.0"></i>
<C9 />
