<script>
	import { hasContext, onDestroy } from 'svelte';
	console.log('init 2.0.0.0.0 0');
	console.log('had 2.0.0.0.0 1 ' + hasContext('a'));
	console.log('init 2.0.0.0.0 2');
	onDestroy(() => console.log('teardown 2.0.0.0.0 3 ' + (document.getElementById('m2.0.0.0.0') !== null)));
</script>

<i id="m2.0.0.0.0"></i>
