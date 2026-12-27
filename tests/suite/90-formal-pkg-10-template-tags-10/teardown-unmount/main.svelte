<script>
	import { mount, unmount } from 'svelte';
	import Inner from './Inner.svelte';
	let host;
	let inner;
	export const start = () => {
		inner = mount(Inner, { target: host });
	};
	export const stop = () => unmount(inner);
</script>

<div bind:this={host}></div>
