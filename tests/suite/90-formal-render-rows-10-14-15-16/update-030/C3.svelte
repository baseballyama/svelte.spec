<script>
	import { hasContext, onDestroy, setContext } from 'svelte';
	console.log('had 0.0.0.0.0 0 ' + hasContext('b'));
	setContext('b', 2);
	onDestroy(() => console.log('teardown 0.0.0.0.0 2 ' + (document.getElementById('m0.0.0.0.0') !== null)));
</script>

<i id="m0.0.0.0.0"></i>
