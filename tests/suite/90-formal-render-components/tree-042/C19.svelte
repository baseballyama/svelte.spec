<script>
	import { hasContext, onDestroy, setContext } from 'svelte';
	console.log('had 0.1.0.2.1.2 0 ' + hasContext('b'));
	setContext('b', 3);
	onDestroy(() => console.log('teardown 0.1.0.2.1.2 2 ' + (document.getElementById('m0.1.0.2.1.2') !== null)));
	onDestroy(() => console.log('teardown 0.1.0.2.1.2 3 ' + (document.getElementById('m0.1.0.2.1.2') !== null)));
</script>

<i id="m0.1.0.2.1.2"></i>
