<script>
	import { hasContext, onDestroy, setContext } from 'svelte';
	console.log('had 2.1.1.1.0.0 0 ' + hasContext('a'));
	setContext('c', 8);
	onDestroy(() => console.log('teardown 2.1.1.1.0.0 2 ' + (document.getElementById('m2.1.1.1.0.0') !== null)));
</script>

<i id="m2.1.1.1.0.0"></i>
