<script>
	import { hasContext, onDestroy, setContext } from 'svelte';
	console.log('had 0.0.2.0.0 0 ' + hasContext('a'));
	setContext('a', 6);
	onDestroy(() => console.log('teardown 0.0.2.0.0 2 ' + (document.getElementById('m0.0.2.0.0') !== null)));
	setContext('b', 7);
</script>

<i id="m0.0.2.0.0"></i>
