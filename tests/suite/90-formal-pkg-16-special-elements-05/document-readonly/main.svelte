<script>
	import { host } from './host.js';
	import Child from './Child.svelte';

	host.reset({ activeElement: host.nodes[0], fullscreenElement: null, pointerLockElement: host.nodes[1], visibilityState: 'visible' });
	const s = $state({ v0: 1, v1: 2, v2: 3, v3: 4 });
	let shown = $state(true);

	export const page = {
		...host,
		variables: () => [s.v0, s.v1, s.v2, s.v3].map(host.name),
		assign: (i, value) => void (s[`v${i}`] = value),
		show: (value) => void (shown = value)
	};
</script>

{#if shown}<Child {s} />{/if}
