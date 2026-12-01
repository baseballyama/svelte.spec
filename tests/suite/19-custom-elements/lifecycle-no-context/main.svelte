<script>
	import { setContext } from 'svelte';
	import './Child.svelte';

	setContext('key', 'value');
</script>

<ce-t-no-context></ce-t-no-context>
