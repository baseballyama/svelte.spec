<script>
	import { getContext } from 'svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	console.log('got 0.0.1.0 0 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 0.0.1.0 1');
		return () => console.log('teardown 0.0.1.0 1 ' + (document.getElementById('m0.0.1.0') !== null));
	});
</script>

<i id="m0.0.1.0"></i>
<C4 />
<C5 />
