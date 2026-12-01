<script>
	import { getAllContexts } from 'svelte';
	import { getUser, hasUser } from './context.js';
	const user = getUser();
</script>

<p>{hasUser()} {user.name} {getAllContexts().size}</p>
