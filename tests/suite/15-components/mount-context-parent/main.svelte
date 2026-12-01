<script>
	import { setContext, onMount, mount, unmount } from 'svelte';
	import Child from './Child.svelte';
	setContext('k', 'main');
	let a;
	let b;
	const roots = [];

	onMount(() => {
		roots.push(mount(Child, { target: a, props: { label: 'onMount' } }));
		return () => roots.forEach((r) => unmount(r));
	});
</script>

<button onclick={() => roots.push(mount(Child, { target: b, props: { label: 'handler' } }))}>go</button>
<div bind:this={a}></div>
<div bind:this={b}></div>
