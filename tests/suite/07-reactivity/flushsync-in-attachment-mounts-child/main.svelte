<script>
	import { flushSync, mount, unmount } from 'svelte';
	import Child from './Child.svelte';
</script>

<div
	{@attach (target) => {
		const app = mount(Child, { target, props: { text: 'hello' } });
		flushSync();
		console.log('after flush');
		return () => unmount(app);
	}}
></div>
