<script>
	import { onDestroy, setContext } from 'svelte';
	setContext('a', 7);
	setContext('b', 6);
	setContext('b', 4);
	onDestroy(() => console.log('teardown 1.1.0.0 3 ' + (document.getElementById('m1.1.0.0') !== null)));
	console.log('init 1.1.0.0 4');
</script>

<i id="m1.1.0.0"></i>
