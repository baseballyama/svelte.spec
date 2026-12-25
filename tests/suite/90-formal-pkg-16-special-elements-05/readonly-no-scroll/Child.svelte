<script>
	import { host } from './host.js';

	let { s } = $props();
</script>

<svelte:window bind:outerHeight={() => s.v0, (v) => (s.v0 = v)} bind:scrollY={() => s.v1, (v) => (s.v1 = v)} bind:devicePixelRatio={() => s.v2, (v) => (s.v2 = v)} />

<output>{host.text(s.v0)}</output>
<output>{host.text(s.v1)}</output>
<output>{host.text(s.v2)}</output>
