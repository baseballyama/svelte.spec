<script>
	import { hasContext, onDestroy } from 'svelte';
	console.log('init 1.0.1.0.0 0');
	console.log('init 1.0.1.0.0 1');
	console.log('had 1.0.1.0.0 2 ' + hasContext('a'));
	onDestroy(() => console.log('teardown 1.0.1.0.0 3 ' + (document.getElementById('m1.0.1.0.0') !== null)));
</script>

<i id="m1.0.1.0.0"></i>
