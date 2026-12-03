<script>
	import { hasContext, onDestroy } from 'svelte';
	console.log('had 1.0.1 0 ' + hasContext('b'));
	onDestroy(() => console.log('teardown 1.0.1 1 ' + (document.getElementById('m1.0.1') !== null)));
	console.log('init 1.0.1 2');
</script>

<i id="m1.0.1"></i>
