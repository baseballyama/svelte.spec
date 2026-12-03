<script>
	import { hasContext, onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 0.0.0.1.0 0 ' + (document.getElementById('m0.0.0.1.0') !== null)));
	console.log('had 0.0.0.1.0 1 ' + hasContext('b'));
	onDestroy(() => console.log('teardown 0.0.0.1.0 2 ' + (document.getElementById('m0.0.0.1.0') !== null)));
</script>

<i id="m0.0.0.1.0"></i>
