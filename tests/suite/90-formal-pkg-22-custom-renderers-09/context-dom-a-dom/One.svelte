<svelte:options customRenderer="./a.js" />
<script>
	import { setContext } from 'svelte';
	import Two from './Two.svelte';
	setContext('one', '1');
	setContext('m', 'one:m');
</script>
<one><Two /></one>
