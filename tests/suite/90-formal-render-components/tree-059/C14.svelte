<script>
	import { hasContext, onDestroy, setContext } from 'svelte';
	console.log('init 1.0.0.0 0');
	setContext('c', 2);
	console.log('had 1.0.0.0 2 ' + hasContext('b'));
	onDestroy(() => console.log('teardown 1.0.0.0 3 ' + (document.getElementById('m1.0.0.0') !== null)));
</script>

<i id="m1.0.0.0"></i>
