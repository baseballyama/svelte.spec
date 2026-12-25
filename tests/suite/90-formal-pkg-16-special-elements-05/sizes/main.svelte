<script>
	import { host } from './host.js';
	import Child from './Child.svelte';

	host.reset({ innerWidth: 800, innerHeight: 600, outerWidth: 1024, outerHeight: 768, devicePixelRatio: 1 });
	const s = $state({ v0: 1, v1: 2, v2: 3, v3: null, v4: undefined });
	let shown = $state(true);

	export const page = {
		...host,
		variables: () => [s.v0, s.v1, s.v2, s.v3, s.v4].map(host.name),
		assign: (i, value) => void (s[`v${i}`] = value),
		show: (value) => void (shown = value)
	};
</script>

{#if shown}<Child {s} />{/if}
