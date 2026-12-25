<script>
	import { setContext } from 'svelte';
	import './Child.svelte';

	setContext('k', 1);
	setContext('j', 5);
</script>

<ce-f-p1906-no-context></ce-f-p1906-no-context>
