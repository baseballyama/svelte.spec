<script>
	import { hasContext, onDestroy, setContext } from 'svelte';
	setContext('c', 5);
	console.log('had 2.1.1.1.0 1 ' + hasContext('a'));
	onDestroy(() => console.log('teardown 2.1.1.1.0 2 ' + (document.getElementById('m2.1.1.1.0') !== null)));
</script>

<i id="m2.1.1.1.0"></i>
