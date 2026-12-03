<script>
	import { setContext, mount, unmount } from 'svelte';
	import Child from './Child.svelte';
	setContext('k', 'main');
	let a;

	$effect(() => {
		const root = mount(Child, { target: a, props: { label: 'effect' } });
		return () => unmount(root);
	});
</script>

<div bind:this={a}></div>
<div
	{@attach (b) => {
		const root = mount(Child, { target: b, props: { label: 'attachment' } });
		return () => unmount(root);
	}}
></div>
