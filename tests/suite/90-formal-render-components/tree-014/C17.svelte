<script>
	import { hasContext, onDestroy, setContext } from 'svelte';
	console.log('init 1.0.0.1 0');
	console.log('init 1.0.0.1 1');
	setContext('a', 3);
	console.log('init 1.0.0.1 3');
	console.log('had 1.0.0.1 4 ' + hasContext('a'));
	onDestroy(() => console.log('teardown 1.0.0.1 5 ' + (document.getElementById('m1.0.0.1') !== null)));
</script>

<i id="m1.0.0.1"></i>
