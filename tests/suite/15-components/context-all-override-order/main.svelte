<script>
	import { setContext } from 'svelte';
	import Middle from './Middle.svelte';
	setContext('a', 'root');
	setContext('z', 'root');
</script>

<Middle />
