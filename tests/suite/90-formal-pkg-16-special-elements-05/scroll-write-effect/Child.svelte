<script>
	import { host } from './host.js';

	let { s } = $props();

	$effect(() => {
		if (s.v1 !== undefined) s.v0 = s.v1;
	});
</script>

<svelte:window bind:scrollY={() => s.v0, (v) => (s.v0 = v)} />

<output>{host.text(s.v0)}</output>
