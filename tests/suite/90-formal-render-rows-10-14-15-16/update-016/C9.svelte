<script>
	import { getContext, hasContext, onMount } from 'svelte';
	import C10 from './C10.svelte';
	onMount(() => {
		console.log('run 2.0 0');
		return () => console.log('teardown 2.0 0 ' + (document.getElementById('m2.0') !== null));
	});
	console.log('got 2.0 1 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 2.0 2');
		return () => console.log('teardown 2.0 2 ' + (document.getElementById('m2.0') !== null));
	});
	console.log('had 2.0 3 ' + hasContext('b'));
</script>

<i id="m2.0"></i>
<C10 />
