<script>
	import { onDestroy, setContext } from 'svelte';
	console.log('init 1.0.1.0 0');
	setContext('a', 8);
	onDestroy(() => console.log('teardown 1.0.1.0 2 ' + (document.getElementById('m1.0.1.0') !== null)));
	onDestroy(() => console.log('teardown 1.0.1.0 3 ' + (document.getElementById('m1.0.1.0') !== null)));
	setContext('c', 1);
</script>

<i id="m1.0.1.0"></i>
