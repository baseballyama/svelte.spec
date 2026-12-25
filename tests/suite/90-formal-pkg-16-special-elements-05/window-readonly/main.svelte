<script>
	import { host } from './host.js';
	import Child from './Child.svelte';

	host.reset({ innerWidth: 800, innerHeight: 600, outerWidth: 1024, outerHeight: 768, devicePixelRatio: 1, online: true });
	const s = $state({ v0: 0, v1: 0, v2: 0, v3: 0, v4: 0, v5: false });
	let shown = $state(true);

	export const page = {
		...host,
		variables: () => [s.v0, s.v1, s.v2, s.v3, s.v4, s.v5].map(host.name),
		assign: (i, value) => void (s[`v${i}`] = value),
		show: (value) => void (shown = value)
	};
</script>

{#if shown}<Child {s} />{/if}
