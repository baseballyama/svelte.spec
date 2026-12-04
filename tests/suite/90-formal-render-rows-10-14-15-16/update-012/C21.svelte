<script>
	import { hasContext, onDestroy } from 'svelte';
	console.log('had 0.2.0.0 0 ' + hasContext('a'));
	onDestroy(() => console.log('teardown 0.2.0.0 1 ' + (document.getElementById('m0.2.0.0') !== null)));
</script>

<i id="m0.2.0.0"></i>
