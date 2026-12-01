<script>
	import { onDestroy } from 'svelte';
	onDestroy(() => console.log('destroy'));
	const v = await Promise.resolve(1);
	throw new Error('late');
</script>

<p>{v}</p>
