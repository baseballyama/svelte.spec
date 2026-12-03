<script>
	import { getContext, onMount } from 'svelte';
	import C15 from './C15.svelte';
	console.log('got 1.1.1.0 0 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 1.1.1.0 1');
		return () => console.log('teardown 1.1.1.0 1 ' + (document.getElementById('m1.1.1.0') !== null));
	});
	$effect(() => {
		console.log('run 1.1.1.0 2');
	});
</script>

<i id="m1.1.1.0"></i>
<C15 />
