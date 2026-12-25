<script>
	import { host } from './host.js';

	let { s } = $props();
</script>

<svelte:window bind:scrollY={() => s.v0, (v) => (s.v0 = v)} bind:scrollX={() => s.v1, (v) => (s.v1 = v)} />

<output>{host.text(s.v0)}</output>
<output>{host.text(s.v1)}</output>
