<script>
	import { hasContext, onDestroy } from 'svelte';
	import C15 from './C15.svelte';
	import C16 from './C16.svelte';
	console.log('had 1.1.0.0 0 ' + hasContext('b'));
	onDestroy(() => console.log('teardown 1.1.0.0 1 ' + (document.getElementById('m1.1.0.0') !== null)));
</script>

<i id="m1.1.0.0"></i>
<C15 />
<C16 />
