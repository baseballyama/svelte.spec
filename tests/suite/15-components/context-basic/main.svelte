<script>
	import { setContext } from 'svelte';
	import Middle from './Middle.svelte';
	const value = { text: 'hello' };
	const returned = setContext('key', value);
</script>

<Middle />
<span>{returned === value}</span>
