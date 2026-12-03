<script>
	import { hasContext, onDestroy, setContext } from 'svelte';
	setContext('a', 7);
	onDestroy(() => console.log('teardown 2.1.0.1.0.0 1 ' + (document.getElementById('m2.1.0.1.0.0') !== null)));
	setContext('b', 1);
	setContext('c', 1);
	console.log('had 2.1.0.1.0.0 4 ' + hasContext('a'));
	onDestroy(() => console.log('teardown 2.1.0.1.0.0 5 ' + (document.getElementById('m2.1.0.1.0.0') !== null)));
</script>

<i id="m2.1.0.1.0.0"></i>
