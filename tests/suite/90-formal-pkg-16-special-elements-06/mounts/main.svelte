<script>
	import { mount, unmount } from 'svelte';
	import Other1 from './Other1.svelte';
	import Other2 from './Other2.svelte';
	const s = $state({ v0: 1, v1: 'u' });
	export const page = {
		set: (i, value) => void (s[`v${i}`] = value),
		mount: (i, target) => mount([Other1, Other2][i - 1], { target, props: { s } }),
		unmount
	};
</script>

<svelte:head>
	<meta name="a1" />
	<title>main {s.v1}</title>
	<meta name="a2" />
</svelte:head>
<p title="ta"></p>
