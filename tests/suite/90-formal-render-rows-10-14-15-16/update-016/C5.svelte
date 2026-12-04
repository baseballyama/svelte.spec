<script>
	import { hasContext, onDestroy, setContext } from 'svelte';
	setContext('c', 9);
	console.log('had 0.0.1 1 ' + hasContext('b'));
	setContext('b', 4);
	onDestroy(() => console.log('teardown 0.0.1 3 ' + (document.getElementById('m0.0.1') !== null)));
	setContext('c', 1);
</script>

<i id="m0.0.1"></i>
