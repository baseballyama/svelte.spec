<script>
	import { hasContext, onDestroy } from 'svelte';
	console.log('had 2.0.1.1 0 ' + hasContext('c'));
	onDestroy(() => console.log('teardown 2.0.1.1 1 ' + (document.getElementById('m2.0.1.1') !== null)));
</script>

<i id="m2.0.1.1"></i>
