<script>
	import { setUser, hasUser } from './context.js';
	import Child from './Child.svelte';
	const before = hasUser();
	const value = { name: 'Bob' };
	const returned = setUser(value);
</script>

<span>{before} {returned === value}</span>
<Child />
