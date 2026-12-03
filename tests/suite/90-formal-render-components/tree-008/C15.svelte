<script>
	import { hasContext, onDestroy } from 'svelte';
	console.log('had 1.0.0.0.1 0 ' + hasContext('b'));
	console.log('had 1.0.0.0.1 1 ' + hasContext('c'));
	onDestroy(() => console.log('teardown 1.0.0.0.1 2 ' + (document.getElementById('m1.0.0.0.1') !== null)));
	console.log('init 1.0.0.0.1 3');
	onDestroy(() => console.log('teardown 1.0.0.0.1 4 ' + (document.getElementById('m1.0.0.0.1') !== null)));
</script>

<i id="m1.0.0.0.1"></i>
