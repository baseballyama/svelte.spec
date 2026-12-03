<script>
	import { onDestroy, setContext } from 'svelte';
	onDestroy(() => console.log('teardown 1.0.0.0.1 0 ' + (document.getElementById('m1.0.0.0.1') !== null)));
	onDestroy(() => console.log('teardown 1.0.0.0.1 1 ' + (document.getElementById('m1.0.0.0.1') !== null)));
	setContext('b', 7);
	onDestroy(() => console.log('teardown 1.0.0.0.1 3 ' + (document.getElementById('m1.0.0.0.1') !== null)));
	console.log('init 1.0.0.0.1 4');
</script>

<i id="m1.0.0.0.1"></i>
