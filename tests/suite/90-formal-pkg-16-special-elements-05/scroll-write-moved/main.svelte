<script>
	import { host } from './host.js';
	import Child from './Child.svelte';

	host.reset({ outerWidth: 1024, scrollX: 7, scrollY: 120 });
	const s = $state({ v0: 1, v1: 2 });
	let shown = $state(true);

	export const page = {
		...host,
		variables: () => [s.v0, s.v1].map(host.name),
		assign: (i, value) => void (s[`v${i}`] = value),
		show: (value) => void (shown = value)
	};
</script>

{#if shown}<Child {s} />{/if}
