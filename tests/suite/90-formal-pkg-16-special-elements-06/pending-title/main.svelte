<script>
	import { mount, unmount } from 'svelte';
	import Other1 from './Other1.svelte';
	const s = $state({ v0: 'a', v1: 1 });
	export const page = {
		set: (i, value) => void (s[`v${i}`] = value),
		mount: (i, target) => mount([Other1][i - 1], { target, props: { s } }),
		unmount
	};
</script>

<svelte:head>
	<title>main</title>
</svelte:head>
