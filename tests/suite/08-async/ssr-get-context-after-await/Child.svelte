<script>
	import { getContext, setContext } from 'svelte';
	import Grandchild from './Grandchild.svelte';

	setContext('child', 'set before await');
	await Promise.resolve();
	const value = getContext('key');
</script>

<p>{value}</p>
<Grandchild />
