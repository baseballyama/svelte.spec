<script>
	import { hasContext, onDestroy } from 'svelte';
	import C4 from './C4.svelte';
	console.log('init 2.0 0');
	console.log('init 2.0 1');
	console.log('had 2.0 2 ' + hasContext('c'));
	onDestroy(() => console.log('teardown 2.0 3 ' + (document.getElementById('m2.0') !== null)));
	$effect.pre(() => {
		console.log('init 2.0 4');
	});
	onDestroy(() => console.log('teardown 2.0 5 ' + (document.getElementById('m2.0') !== null)));
</script>

<i id="m2.0"></i>
<C4 />
