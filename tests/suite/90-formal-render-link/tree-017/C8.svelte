<script>
	import { getContext, hasContext, onMount } from 'svelte';
	import C9 from './C9.svelte';
	console.log('had 0.1.0.2 0 ' + hasContext('a'));
	console.log('got 0.1.0.2 1 ' + String(getContext('a')));
	console.log('got 0.1.0.2 2 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 0.1.0.2 3');
	});
	onMount(() => {
		console.log('run 0.1.0.2 4');
		return () => console.log('teardown 0.1.0.2 4 ' + (document.getElementById('m0.1.0.2') !== null));
	});
</script>

<i id="m0.1.0.2"></i>
<C9 />
